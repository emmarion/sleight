module Cast = struct
  external to_any : 'a -> Obj.t = "%identity"
  external of_any : Obj.t -> 'a = "%identity"
  external cast : 'a -> 'b = "%identity"
end
open Cast

type slice = string * int * int

type loc = At of { file : string; line : Z.t; col : Z.t } | NoLoc | Unknown | Framed of int * loc
type name = Src of string | Gen of Z.t * string
type mult = Erased | Many | Unique
type reading = MintedIs | MintedType
type raw = Atom of loc * name | Handle of loc * int * reading * mult * Obj.t | Wild of loc | Nat of loc * Z.t | Char of loc * int | Str of loc * string | List of loc * raw list

(* Each extern type one level deep, in the order and arities of its model's constructors: [_view] takes a host
   value apart into the constructor at the top and host values below, [_of] puts one together. *)
type 'v nat = Zero | Succ of 'v
type 'v half = HZ | H1 of 'v | H2 of 'v
type 'v str = SNil | SCons of 'v * 'v
type 'v rope = REmpty | RStr of 'v | RCat of 'v * 'v | RChar of 'v
type cmp = CLt | CEq | CGt
type dec = Yes | No
type eq_dec = Equal | Unequal
type bit = Bit0 | Bit1

let () = if Sys.int_size <> 63 || not (Obj.is_int (to_any (Z.of_int max_int))) then failwith "this runtime needs 63-bit ints, and zarith holding every value below 2^62 unboxed"
let () = if Sys.max_array_length >= 1 lsl 54 || Sys.max_string_length >= 1 lsl 57 then failwith "this runtime needs arrays shorter than 2^54 and byte strings shorter than 2^57"

let nat_view ~z ~nat v = let n = z v in if n == Z.zero then Zero else Succ (nat (Z.pred n))
let nat_of ~z ~nat = function Zero -> nat Z.zero | Succ p -> nat (Z.succ (z p))

(* A number halved: H1 m is 2m+1, H2 m is 2m+2, so every positive integer has one view. *)
let half_view ~z ~nat v =
  let n = z v in
  if n == Z.zero then HZ else let m = nat (Z.shift_right (Z.pred n) 1) in if Z.is_odd n then H1 m else H2 m
let half_of ~z ~nat = function HZ -> nat Z.zero | H1 m -> nat (Z.succ (Z.shift_left (z m) 1)) | H2 m -> nat (Z.add (Z.shift_left (z m) 1) (Z.of_int 2))

(* A cons list of Char held as a slice of a byte string: the tail is a slice over the same buffer. *)
let str_view ~slice ~u8 ~str v = let s, o, l = slice v in if l = 0 then SNil else SCons (u8 (Z.of_int (Char.code (String.unsafe_get s o))), str (s, o + 1, l - 1))
let str_of ~z ~slice ~str = function
  | SNil -> str ("", 0, 0)
  | SCons (c, rest) -> let s, o, l = slice rest in str (String.make 1 (Char.chr (Z.to_int (z c))) ^ String.sub s o l, 0, l + 1)

(* The source spelling a printed literal reads back from (lib/literal.ml), shared with extracted programs: a
   character bare where the reader's word syntax admits it, hexadecimal otherwise, and a string escaped the way
   the reader unescapes. A Nat spells as Z.to_string. *)
(* An application's rendering (section 45): a last argument that is itself an application keeps its own parens
   off and is written with `$` (DESIGN 2), so a right spine ends in no pile of them. [render] walks a work list,
   each field computed only when it is reached, and each item owing the parens it closes. One definition serves
   the interpreter, an extracted program and slc's output, as lit_char does. *)
type shown = Leaf of string | Node of string * (unit -> shown) list

let render s =
  let b = Buffer.create 64 in
  let add = Buffer.add_string b in
  let rec go = function
    | [] -> Buffer.contents b
    | (pre, last, closes, f) :: rest -> (
        add pre;
        match f () with
        | Leaf t -> add t; add (String.make closes ')'); go rest
        | Node (name, fields) ->
            add (if last then "$ " else "("); add name;
            let closes = if last then closes else closes + 1 in
            let n = List.length fields in
            if n = 0 then (add (String.make closes ')'); go rest)
            else go (List.mapi (fun i f -> if i = n - 1 then (" ", true, closes, f) else (" ", false, 0, f)) fields @ rest))
  in
  go [ ("", false, 0, fun () -> s) ]

let lit_char c =
  if c = 32 then "#\\space"
  else if c = 10 then "#\\newline"
  else if c = 9 then "#\\tab"
  else if c >= 0x21 && c <= 0x7e && not (String.contains "();" (Char.chr c)) then Printf.sprintf "#\\%c" (Char.chr c)
  else Printf.sprintf "#\\x%02x" c

let lit_string s =
  let buf = Buffer.create (String.length s + 2) in
  Buffer.add_char buf '"';
  String.iter (fun c -> Buffer.add_string buf (match c with '"' -> "\\\"" | '\\' -> "\\\\" | '\n' -> "\\n" | '\t' -> "\\t" | ' ' .. '~' -> String.make 1 c | c -> Printf.sprintf "\\x%02x" (Char.code c))) s;
  Buffer.add_char buf '"';
  Buffer.contents buf

let add = Z.add
let sub = Z.sub
let mul = Z.mul
let div = Z.div
let divmod = Z.div_rem
let order c = if c < 0 then CLt else if c = 0 then CEq else CGt
let nat_cmp a b = order (Z.compare a b)
let decide b = if b then Yes else No
let lt_dec a b = decide (Z.lt a b)
let nat_zero_dec a = decide (a == Z.zero)
let eq_dec b = if b then Equal else Unequal
let bit b = if b then Bit1 else Bit0
let nat_eq a b = eq_dec (if Obj.is_int (to_any a) then a == b else Z.equal a b)
let bit_length n = Z.of_int (Z.numbits n)
let bit_test n k = bit (Z.fits_int k && Z.testbit n (Z.to_int k))
let nat_mod = Z.rem
let nat_halve n = n
let shl n k = if n == Z.zero then Z.zero else Z.shift_left n (Z.to_int k)
let nat_and = Z.logand
let nat_or = Z.logor
let nat_xor = Z.logxor
let shr n k = if Z.fits_int k then Z.shift_right n (Z.to_int k) else Z.zero
let small (a : Z.t) : int = cast a
let u62 f a b : Z.t = cast (f (small a) (small b) : int)
let u62_add = u62 ( + )
let u62_sub = u62 ( - )
let u62_mul = u62 ( * )
let u62_div = u62 ( / )
let u62_mod = u62 ( mod )
let u62_shl = u62 ( lsl )
let u62_shr = u62 ( lsr )
let u62_and = u62 ( land )
let u62_or = u62 ( lor )
let u62_xor = u62 ( lxor )
let u62_inc a : Z.t = cast (small a + 1 : int)
let u62_dec a : Z.t = cast (small a - 1 : int)
let u62_divmod a b = (u62_div a b, u62_mod a b)
let u62_cmp a b = order (compare (small a) (small b))
let u62_lt_dec a b = decide (small a < small b)
let nat_fits_u62 a = decide (Obj.is_int (to_any a))
let u62_eq a b = eq_dec (small a = small b)
let u62_bit_length = bit_length
let u62_bit_test n k = bit ((small n lsr small k) land 1 = 1)
let popcount n = Z.of_int (Z.popcount n)
let trailing_zeros n = Z.of_int (Z.trailing_zeros n)
let u62_popcount n : Z.t =
  let x = small n in
  let x = x - ((x lsr 1) land 0x1555555555555555) in
  let x = (x land 0x3333333333333333) + ((x lsr 2) land 0x3333333333333333) in
  cast ((((x + (x lsr 4)) land 0x0f0f0f0f0f0f0f0f) * 0x0101010101010101) lsr 56 : int)
let u62_trailing_zeros = trailing_zeros
let trim (s, o, l) = (String.sub s o l, 0, l)
let str_cmp (s1, o1, l1) (s2, o2, l2) =
  let n = if l1 < l2 then l1 else l2 in
  let rec go i =
    if i = n then if l1 < l2 then CLt else if l1 = l2 then CEq else CGt
    else if String.unsafe_get s1 (o1 + i) < String.unsafe_get s2 (o2 + i) then CLt
    else if String.unsafe_get s1 (o1 + i) > String.unsafe_get s2 (o2 + i) then CGt
    else go (i + 1)
  in
  go 0
let str_length (_, _, l) = Z.of_int l
let str_eq (s1, o1, l1) (s2, o2, l2) =
  let rec go i = i = l1 || (String.unsafe_get s1 (o1 + i) = String.unsafe_get s2 (o2 + i) && go (i + 1)) in
  eq_dec (l1 = l2 && go 0)
let str_get (s, o, _) i = Z.of_int (Char.code (String.unsafe_get s (o + Z.to_int i)))
let str_split (s, o, l) k = let k = Z.to_int k in ((s, o, k), (s, o + k, l - k))
let nat_str n = let s = Z.to_string n in (s, 0, String.length s)
let str_nat (s, o, l) =
  let rec digits i = i = l || (s.[o + i] >= '0' && s.[o + i] <= '9' && digits (i + 1)) in
  if l > 0 && digits 0 && (l = 1 || s.[o] <> '0') then Some (Z.of_substring s ~pos:o ~len:l) else None
let nat_of_string s = str_nat (s, 0, String.length s)
let append ((s1, o1, l1) as a) ((s2, o2, l2) as b) =
  if l1 = 0 then b else if l2 = 0 then a
  else let buf = Bytes.create (l1 + l2) in Bytes.blit_string s1 o1 buf 0 l1; Bytes.blit_string s2 o2 buf l1 l2; (Bytes.unsafe_to_string buf, 0, l1 + l2)

(* A rope flattened into one buffer, its leaves in order, or a lone string leaf as it is. [rope] views a node,
   [slice] and [z] read the two kinds of leaf, [str] makes the result. *)
let flatten ~rope ~slice ~z ~str root =
  match rope root with
  | RStr s -> str (slice s)
  | _ ->
      let rec walk leaf acc = function
        | [] -> acc
        | v :: rest -> (
            match rope v with
            | REmpty -> walk leaf acc rest
            | RCat (a, b) -> walk leaf acc (a :: b :: rest)
            | node -> walk leaf (leaf acc node) rest)
      in
      let buf = Bytes.create (walk (fun n -> function RStr s -> let _, _, l = slice s in n + l | RChar _ -> n + 1 | _ -> n) 0 [ root ]) in
      let n =
        walk
          (fun j -> function
            | RStr s -> let s, o, l = slice s in Bytes.blit_string s o buf j l; j + l
            | RChar c -> Bytes.set buf j (Char.chr (Z.to_int (z c))); j + 1
            | _ -> j)
          0 [ root ]
      in
      str (Bytes.unsafe_to_string buf, 0, n)

type 'a array_model = ANil | ACons of 'a * 'a
type 'v list_model = Nil | Cons of 'v * 'v
type 'v pos_model = NoPos | MkPos of 'v * 'v * 'v
type 'v symbol_model = SName of 'v | SGen of 'v * 'v
type 'v raw_model = RawSymbol of 'v * 'v | RawWild of 'v | RawList of 'v * 'v | RawSettled of 'v * 'v

let rec pos_view ~str ~nat = function At { file; line; col } -> MkPos (str file, nat line, nat col) | NoLoc | Unknown -> NoPos | Framed (_, l) -> pos_view ~str ~nat l

let raw_view ~handle ~symbol ~get ~str ~nat ~pos ~list ~raw v =
  let p l = pos (pos_view ~str ~nat l) in
  match get v with
  | Atom (l, Src s) -> RawSymbol (p l, symbol (SName (str s)))
  | Atom (l, Gen (n, s)) -> RawSymbol (p l, symbol (SGen (nat n, str s)))
  | Handle (l, x, r, m, v) -> RawSettled (p l, handle (x, r, m, v))
  | Nat _ | Char _ | Str _ -> invalid_arg "raw_view: a literal is a handle in a macro's arguments"
  | Wild l -> RawWild (p l)
  | List (l, xs) -> RawList (p l, List.fold_left (fun rest x -> list (Cons (raw x, rest))) (list Nil) (List.rev xs))

let raw_fields = function
  | RawSymbol (p, s) -> (0, [ p; s ]) | RawWild p -> (1, [ p ]) | RawList (p, xs) -> (2, [ p; xs ]) | RawSettled (p, h) -> (3, [ p; h ])
let raw_model i fs = match (i, fs) with
  | 0, [ p; s ] -> RawSymbol (p, s) | 1, [ p ] -> RawWild p | 2, [ p; xs ] -> RawList (p, xs) | 3, [ p; h ] -> RawSettled (p, h) | _ -> invalid_arg "raw_model"

let raw_of ~unhandle ~unsymbol ~text ~z ~pos ~list ~raw m =
  let l p = match pos p with NoPos -> NoLoc | MkPos (f, line, col) -> At { file = text f; line = z line; col = z col } in
  let items v = let rec go acc v = match list v with Nil -> List.rev acc | Cons (x, rest) -> go (raw x :: acc) rest in go [] v in
  match m with
  | RawSymbol (p, s) -> Atom (l p, match unsymbol s with SName t -> Src (text t) | SGen (n, t) -> Gen (z n, text t))
  | RawSettled (p, h) -> unhandle (l p) h
  | RawWild p -> Wild (l p)
  | RawList (p, xs) -> List (l p, items xs)

(* No host float is ever a value of the language, so no array is a flat float array, and an extracted template
   types an array's elements as [word] rather than [Obj.t], which lets OCaml skip its float check on each access.
   A word may be an immediate or a pointer, never a float. *)
type word = ..

let array_view ~array ~wrap v =
  let a = array v in
  let length = Array.length a in
  if length = 0 then ANil else ACons (cast (Array.unsafe_get (cast a : word array) 0), wrap (Array.sub a 1 (length - 1)))

let array_of ~array ~wrap = function ANil -> wrap [||] | ACons (x, tail) -> wrap (Array.append [| x |] (array tail))
let array_new ~blank n = Array.make (Z.to_int n) blank
let array_make n x = array_new ~blank:x n

let array_swap a i x =
  let a = (cast a : word array) in
  let old = Array.unsafe_get a (small i) in
  Array.unsafe_set a (small i) (cast x : word);
  cast old

let array_pluck a i = cast (Array.unsafe_get (cast a : word array) (small i))
let array_get = array_pluck
let array_get_many = array_pluck
let array_place a i x = Array.unsafe_set (cast a : word array) (small i) (cast x : word)
let array_length a = Z.of_int (Array.length a)
let array_length_many = array_length
let array_length_dec (_ : 'a array) = Yes
let array_length_dec_many = array_length_dec
let array_swap_imm a i x =
  let a = (cast a : int array) in
  let old = Array.unsafe_get a (small i) in
  Array.unsafe_set a (small i) (cast x : int);
  cast old

let array_place_imm a i x = Array.unsafe_set (cast a : int array) (small i) (cast x : int)
let list_to_array ~list v = let rec go acc v = match list v with Nil -> Array.of_list (List.rev acc) | Cons (x, rest) -> go (x :: acc) rest in go [] v

let byte (b : bytes) i = Z.of_int (Char.code (Bytes.unsafe_get b i))
let bytes_view ~bytes ~u8 ~wrap v =
  let b = bytes v in
  let length = Bytes.length b in
  if length = 0 then ANil else ACons (u8 (byte b 0), wrap (Bytes.sub b 1 (length - 1)))

let bytes_of ~z ~bytes ~wrap = function ANil -> wrap Bytes.empty | ACons (x, tail) -> wrap (Bytes.cat (Bytes.make 1 (Char.unsafe_chr (small (z x)))) (bytes tail))
let bytes_make n x = Bytes.make (Z.to_int n) (Char.unsafe_chr (small x))
let bytes_get b i = byte b (small i)
let bytes_get_many = bytes_get
let bytes_set b i x = Bytes.unsafe_set b (small i) (Char.unsafe_chr (small x))
let bytes_length b = Z.of_int (Bytes.length b)
let bytes_length_many = bytes_length
let bytes_length_dec (_ : bytes) = Yes
let bytes_length_dec_many = bytes_length_dec
let str_bytes_copy (s, o, l) = let b = Bytes.create l in Bytes.blit_string s o b 0 l; b
let bytes_str b = (Bytes.unsafe_to_string b, 0, Bytes.length b)
let bytes_copy = Bytes.copy
external bytes_get16u : bytes -> int -> int = "%caml_bytes_get16u"
external bytes_set16u : bytes -> int -> int -> unit = "%caml_bytes_set16u"
external bytes_get32u : bytes -> int -> int32 = "%caml_bytes_get32u"
external bytes_set32u : bytes -> int -> int32 -> unit = "%caml_bytes_set32u"
external string_get16u : string -> int -> int = "%caml_string_get16u"
external string_get32u : string -> int -> int32 = "%caml_string_get32u"
external swap16 : int -> int = "%bswap16"
external swap32 : int32 -> int32 = "%bswap_int32"
let le16 x = if Sys.big_endian then swap16 x else x
let le32 x = if Sys.big_endian then swap32 x else x
let u32 x = Int32.to_int (le32 x) land 0xFFFF_FFFF
let le_get16 b i = le16 (bytes_get16u b i)
let le_get32 b i = u32 (bytes_get32u b i)
let le_set16 b i v = bytes_set16u b i (le16 v)
let le_set32 b i v = bytes_set32u b i (le32 (Int32.of_int v))
let le_sget16 s i = le16 (string_get16u s i)
let le_sget32 s i = u32 (string_get32u s i)
let bytes_get16 b i = Z.of_int (le_get16 b (small i))
let bytes_get16_many = bytes_get16
let bytes_get32 b i = Z.of_int (le_get32 b (small i))
let bytes_get32_many = bytes_get32
let bytes_set16 b i v = le_set16 b (small i) (small v)
let bytes_set32 b i v = le_set32 b (small i) (small v)
let str_get16 (s, o, _) i = Z.of_int (le_sget16 s (o + small i))
let str_get32 (s, o, _) i = Z.of_int (le_sget32 s (o + small i))
let bytes_fill b i n x = Bytes.unsafe_fill b (small i) (small n) (Char.unsafe_chr (small x))
external bytes_get64u : bytes -> int -> int64 = "%caml_bytes_get64u"
external swap64 : int64 -> int64 = "%bswap_int64"
let be64 x = if Sys.big_endian then x else swap64 x
let range_compare a i m b j n =
  if i = 0 && j = 0 && m = Bytes.length a && n = Bytes.length b then Bytes.compare a b else
  let len = if m < n then m else n in
  let rec bytewise k =
    if k = len then compare m n
    else let c = Char.code (Bytes.unsafe_get a (i + k)) - Char.code (Bytes.unsafe_get b (j + k)) in if c <> 0 then c else bytewise (k + 1) in
  let rec words k =
    if k + 8 > len then bytewise k
    else let x = bytes_get64u a (i + k) and y = bytes_get64u b (j + k) in
      if Int64.equal x y then words (k + 8) else Int64.unsigned_compare (be64 x) (be64 y) in
  words 0
let bytes_cmp a i m b j n = order (range_compare a (small i) (small m) b (small j) (small n))
let bytes_cmp_many = bytes_cmp
let bytes_cmp_unique_many = bytes_cmp
let array_copy = Array.copy
external array_unsafe_sub : 'a array -> int -> int -> 'a array = "caml_array_sub"
external array_unsafe_blit : 'a array -> int -> 'a array -> int -> int -> unit = "caml_array_blit"
let bytes_sub b i n = let r = Bytes.create (small n) in Bytes.unsafe_blit b (small i) r 0 (small n); r
let bytes_blit src i dst j n = Bytes.unsafe_blit src (small i) dst (small j) (small n)
let bytes_blit_many = bytes_blit
let array_sub a i n = array_unsafe_sub a (small i) (small n)
let array_blit src i dst j n = array_unsafe_blit src (small i) dst (small j) (small n)
let array_blit_many = array_blit
let array_move = array_blit
(* Array.blit calls caml_modify per element when the destination is in the major heap, immediates included
   (runtime/array.c, 4.14 through 5.5). caml_blit_bytes is a plain memmove there; on 4.14.1 it measured
   4-18x faster than Array.blit on an old destination and about even on a young one. *)
external blit_words : Obj.t -> int -> Obj.t -> int -> int -> unit = "caml_blit_bytes" [@@noalloc]
let array_blit_imm src i dst j n = let w = Sys.word_size / 8 in blit_words (to_any src) (small i * w) (to_any dst) (small j * w) (small n * w)
let array_blit_many_imm = array_blit_imm
let array_move_imm = array_blit_imm

type slot_find = SlotFound of int | SlotMissing
type slot_intern = SlotExisting of int | SlotAdded of int

type slots = {
  mutable keys : word array;  (* the slot of each id, the oldest at 0 *)
  mutable count : int;  (* the ids in use, so the next one to give out; at most the length of [keys] *)
  old : (int, int) Hashtbl.t;  (* address to id for the ids below [young_from], whose blocks a minor collection has promoted *)
  young : (int, int) Hashtbl.t;  (* address to id for the ids from [young_from], valid until the next minor collection *)
  mutable young_from : int;  (* the first id given out since [sentinel] was allocated *)
  mutable sentinel : int ref;  (* a block allocated young, which the next minor collection moves *)
  mutable sentinel_at : int;  (* [sentinel]'s address when it was allocated *)
  mutable compactions_seen : int }  (* [compactions] when [old] was last built; -1 forces a rebuild *)

let address (x : word) : int = 2 * (Obj.magic (Sys.opaque_identity x) : int)
(* An earlier version counted compactions with a GC alarm, as below. It appeared to work on OCaml 5.5.1 but not
   on 4.14.1, where Gc.compact seemed to run the alarm before compacting, so the count lagged a major cycle and
   lookups after a compaction could miss (tests/slots_compact.sl):
     let compactions = ref 0
     let watch_compactions =
       lazy
         (let seen = ref (Gc.quick_stat ()).compactions in
          ignore (Gc.create_alarm (fun () -> let c = (Gc.quick_stat ()).compactions in if c <> !seen then (seen := c; incr compactions)))) *)
let compactions () = (Gc.quick_stat ()).compactions

let renew_sentinel t = let s = ref 0 in t.sentinel <- s; t.sentinel_at <- address (cast s)
let moved t = address (cast t.sentinel) <> t.sentinel_at

let rec sync t =
  let rehash from =
    for i = from to t.count - 1 do Hashtbl.add t.old (address t.keys.(i)) i done;
    Hashtbl.reset t.young; t.young_from <- t.count; renew_sentinel t; sync t in
  if t.compactions_seen <> compactions () then begin
    t.compactions_seen <- compactions ();
    Hashtbl.reset t.old;
    rehash 0
  end
  else if moved t then rehash t.young_from

let slots_new () =
  { keys = [||]; count = 0; old = Hashtbl.create 16; young = Hashtbl.create 16; young_from = 0;
    sentinel = ref 0; sentinel_at = 0; compactions_seen = -1 }

let rec slots_lookup t (s : word) =
  sync t;
  let compacted = t.compactions_seen and a = address s in
  let hit = List.find_opt (fun i -> t.keys.(i) == s) in
  let r = match hit (Hashtbl.find_all t.young a) with Some i -> Some i | None -> hit (Hashtbl.find_all t.old a) in
  ignore (Sys.opaque_identity (ref ()));
  if moved t || compacted <> compactions () then slots_lookup t s else r

let slots_find t s = match slots_lookup t (cast s) with Some i -> SlotFound i | None -> SlotMissing

let slots_add t s =
  let s = (cast s : word) and i = t.count in
  sync t;
  if i = Array.length t.keys then begin
    let keys = Array.make (max 8 (2 * i)) s in
    Array.blit t.keys 0 keys 0 i; t.keys <- keys
  end;
  t.keys.(i) <- s; t.count <- i + 1;
  Hashtbl.add t.young (address s) i; sync t;
  i

let slots_intern t s = match slots_lookup t (cast s) with Some i -> SlotExisting i | None -> SlotAdded (slots_add t s)

let slots_length t = t.count
let slots_keys t = Array.sub t.keys 0 t.count

type 'v slots_model = MkSlots of 'v
let slots_view ~slots ~list v = MkSlots (Array.fold_left (fun rest k -> list (Cons (cast k, rest))) (list Nil) (slots_keys (slots v)))
let slots_of ~list ~wrap (MkSlots l) =
  let rec oldest_first acc v = match list v with Nil -> acc | Cons (k, rest) -> oldest_first (k :: acc) rest in
  let t = slots_new () in
  List.iter (fun k -> ignore (slots_add t k)) (oldest_first [] l);
  wrap t

let heap_ints code f =
  let n = ref (-1) in
  String.iter (fun c -> if c = ' ' then (if !n >= 0 then f !n; n := -1) else n := 10 * max !n 0 + Char.code c - 48) code;
  if !n >= 0 then f !n

let heap_alloc kinds texts code =
  let entries = ref [] and sized = ref (-1) and at = ref 0 in
  let text n = at := !at + n; !at - n in
  let make k n = match k with
    | 0 -> to_any (Array.make n (to_any ()))
    | 1 -> to_any (Bytes.sub (Bytes.unsafe_of_string texts) (text n) n)
    | 2 -> to_any ((String.sub texts (text n) n, 0, n) : slice)
    | _ -> to_any (Z.of_substring texts ~pos:(text n) ~len:n) in
  heap_ints code (fun x ->
    if !sized >= 0 then (entries := make !sized x :: !entries; sized := -1)
    else if x < 4 then sized := x
    else entries := kinds.(x - 4) () :: !entries);
  Array.of_list (List.rev !entries)

let heap_fill heap code =
  let held = [| 0; 0 |] and at = ref 0 in
  heap_ints code (fun x ->
    if !at < 2 then (held.(!at) <- x; incr at)
    else begin
      at := 0;
      let dest = heap.(held.(0)) and code = held.(1) lsr 1 in
      let v = if held.(1) land 1 = 1 then to_any x else if x = 0 then failwith "a store from no heap entry" else heap.(x - 1) in
      if code = 0 then ignore (slots_add (cast dest) v) else Obj.set_field dest (code - 1) v
    end)
