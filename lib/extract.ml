open Term
module V = Value
module IntMap = V.IntMap

let sanitize s = String.map (fun c -> if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') then c else '_') s
let var x = if x < 0 then Printf.sprintf "l%d" (- x) else Printf.sprintf "v%d%s" x (match Hashtbl.find_opt Env.names x with Some (Src n) -> "_" ^ sanitize n | Some (Gen (g, n)) -> "_g" ^ Z.to_string g ^ "_" ^ sanitize n | None -> "")
let concat = String.concat
let params vs = if vs = [] then "()" else concat " " (List.map (fun v -> "(" ^ v ^ " : Obj.t)") vs)
let arrows n = concat " -> " (List.init (max n 1) (fun _ -> if n = 0 then "unit" else "Obj.t") @ [ "Obj.t" ])
let args es = if es = [] then "()" else concat " " es
let obj_tuple n = concat " * " (List.init n (fun _ -> "Obj.t"))
let tuple = function [] -> "(to_any ())" | [ e ] -> e | es -> Printf.sprintf "(to_any (%s))" (concat ", " es)
let untuple vs e body =
  match vs with
  | [] -> body
  | [ v ] -> Printf.sprintf "(let %s = %s in %s)" v e body
  | vs -> Printf.sprintf "(let (%s) = (of_any %s : %s) in %s)" (concat ", " vs) e (obj_tuple (List.length vs)) body
let quote s = "\"" ^ String.escaped s ^ "\""
let quotes ss = "[" ^ String.concat "; " (List.map quote ss) ^ "]"
let z n = Printf.sprintf "(Z.of_string %s)" ("\"" ^ Z.to_string n ^ "\"")
let reading = function Ffi_core.MintedIs -> "Ffi_core.MintedIs" | MintedType -> "Ffi_core.MintedType"
let handle x r m = Printf.sprintf "(%d), %s, Ffi_core.%s" x (reading r) (String.capitalize_ascii (Term.mult_name m))
let handle_ty = "int * Ffi_core.reading * Ffi_core.mult * Obj.t"

let rec raw value r =
  let rec l = function
    | Ffi_core.At { file; line; col } -> Printf.sprintf "(Ffi_core.At { file = %s; line = %s; col = %s })" (quote file) (z line) (z col)
    | NoLoc -> "Ffi_core.NoLoc" | Unknown -> "Ffi_core.Unknown" | Framed (_, p) -> l p in
  match r with
  | Ffi_core.Atom (p, Src s) -> Printf.sprintf "(Ffi_core.Atom (%s, Ffi_core.Src %s))" (l p) (quote s)
  | Ffi_core.Atom (p, Gen (g, s)) -> Printf.sprintf "(Ffi_core.Atom (%s, Ffi_core.Gen (%s, %s)))" (l p) (z g) (quote s)
  | Ffi_core.Handle (p, x, r, m, v) -> Printf.sprintf "(Ffi_core.Handle (%s, %s, %s))" (l p) (handle x r m) (value (Obj.obj v))
  | Nat (p, n) -> Printf.sprintf "(Ffi_core.Nat (%s, %s))" (l p) (z n)
  | Char (p, c) -> Printf.sprintf "(Ffi_core.Char (%s, %d))" (l p) c
  | Str (p, s) -> Printf.sprintf "(Ffi_core.Str (%s, %s))" (l p) (quote s)
  | Wild p -> Printf.sprintf "(Ffi_core.Wild %s)" (l p)
  | List (p, xs) -> Printf.sprintf "(Ffi_core.List (%s, [ %s ]))" (l p) (concat "; " (List.map (raw value) xs))

(* An extern type's unwrap into its model's shape and the wrap back (lib/ffi_core.ml's views), over Obj.t. *)
let externs =
  let view name lower args args' = Printf.sprintf "let des_%s v = to_any (Ffi_core.%s_view %s v)\nlet con_%s v = Ffi_core.%s_of %s (of_any v)" name lower args name lower args' in
  [ ("Array", view "Array" "array" "~array:of_any ~wrap:to_any" "~array:of_any ~wrap:to_any");
    ("Slots", view "Slots" "slots" "~slots:of_any ~list:to_any" "~list:of_any ~wrap:to_any");
    ("Nat", view "Nat" "nat" "~z:of_any ~nat:to_any" "~z:of_any ~nat:to_any");
    ("Half", view "Half" "half" "~z:of_any ~nat:to_any" "~z:of_any ~nat:to_any");
    ("Bytes", view "Bytes" "bytes" "~bytes:of_any ~u8:to_any ~wrap:to_any" "~z:of_any ~bytes:of_any ~wrap:to_any");
    ("String", view "String" "str" "~slice:of_any ~u8:to_any ~str:to_any" "~z:of_any ~slice:of_any ~str:to_any");
    ( "Raw",
      "let des_Raw v = to_any (Ffi_core.raw_view ~handle:to_any ~symbol:to_any ~get:of_any ~str:(fun s -> to_any ((s, 0, String.length s) : Ffi_core.slice)) ~nat:to_any ~pos:to_any ~list:to_any ~raw:to_any v)\n\
       let con_Raw v = to_any (Ffi_core.raw_of ~unhandle:(fun l h -> let x, r, m, v = (of_any h : int * Ffi_core.reading * Ffi_core.mult * Obj.t) in Ffi_core.Handle (l, x, r, m, v)) ~unsymbol:of_any ~text:(fun v -> let (s, o, l) = (of_any v : Ffi_core.slice) in String.sub s o l) ~z:of_any ~pos:of_any ~list:of_any ~raw:of_any (of_any v))" ) ]

type shape = Ext of string | Tagged of int list | Untagged of int list | Union

let arities adt = List.map (fun c -> c.V.arity) adt.V.ctors
let plain_shape adt = if adt.V.ext <> None && !V.use_externs || adt.V.tagged then Tagged (arities adt) else if adt.V.newtype then Untagged (arities adt) else Union
let shape adt = if adt.V.ext <> None && !V.use_externs then Ext adt.tname else plain_shape adt

type scope = { capture : V.venv; locals : (id * int) list }

type rhs = Heap of int | Imm of int | Text of string
type known = Named of rhs | Once
type kind = KArray of int | KBytes of string | KStr of string | KNumber of string | KThunk of string
type task = Visit of V.value | Store of int * int | Build of int * (string list -> string) | Share of V.value

type cx = {
  env : Env.t;
  adts : V.adt list;
  shapes : int list list ref;
  defined : (id, string) Hashtbl.t;
  captured : (V.value * string) list ref;
  ids : Ffi_core.slots;
  known : (int, known) Hashtbl.t;
  kinds : (string, int) Hashtbl.t;
  allocs : Buffer.t;
  texts : Buffer.t;
  size : int ref;
  stores : Buffer.t;
  interned : (kind, int) Hashtbl.t;
  shared : int ref;
  closures : (V.closure * string) list ref;
  out : Buffer.t;
  fills : string list ref;
  actions : Buffer.t;
  shows : (term * string * int * string ref) list ref;
  words : Buffer.t;
  narrows : ((int list * int list) * string) list ref;
  temps : int ref;
}

(* An extern type's match and builds are its templates (lib/ffi_templates.txt) unless stripped, or where it
   has none, its runtime view; a template's temporaries are numbered per instantiation. *)
let templates = ref true
let reads = ref []
let writes = ref []
let output_bytes = ref None
let with_env = ref true
let with_exec = ref true
let template key = if !templates then Ffi_templates.find key else None
let stamp cx = incr cx.temps; !(cx.temps)

let shape_index cx ns =
  let rec go i = function s :: rest -> if s = ns then i else go (i + 1) rest | [] -> cx.shapes := !(cx.shapes) @ [ ns ]; i in
  go 0 !(cx.shapes)
let type_name cx ns = "t" ^ string_of_int (shape_index cx ns)
let ctor_at cx ns i = Printf.sprintf "K%d_%d" (shape_index cx ns) i
let wide ns = List.length (List.filter (( <> ) 0) ns) > 244
let wide_ctor cx ns = Printf.sprintf "K%d_w" (shape_index cx ns)
let widest ns = List.fold_left max 0 ns

let field_names n = List.init n (fun i -> Printf.sprintf "f%d" i)
let fields c = field_names c.V.arity
let pattern_at name fs = if fs = [] then name else Printf.sprintf "%s (%s)" name (concat ", " fs)
let field_binds fs = concat "; " (List.mapi (fun i f -> Printf.sprintf "f%d = %s" i f) fs)
let mutable_fields fs = "{ " ^ field_binds fs ^ " }"
let payload_fields n = concat "; " (List.init n (fun i -> Printf.sprintf "mutable f%d : Obj.t" i))
let mutable_payload n = "{ " ^ payload_fields n ^ " }"
let pattern ?(fill = "_") cx c fs =
  let ns = arities c.V.adt in
  if fs = [] then ctor_at cx ns c.index
  else if wide ns then
    let pad = List.init (widest ns - List.length fs) (fun _ -> fill) in
    Printf.sprintf "%s { d = %d; %s }" (wide_ctor cx ns) c.index (field_binds (fs @ pad))
  else ctor_at cx ns c.index ^ " " ^ mutable_fields fs
let narrow cx ns live =
  let key = (ns, live) in
  match List.assoc_opt key !(cx.narrows) with
  | Some name -> name
  | None ->
      let name = Printf.sprintf "%s_n%d" (type_name cx ns) (List.length !(cx.narrows)) in
      cx.narrows := (key, name) :: !(cx.narrows);
      name

let one_pattern cx n es =
  let k = ctor_at cx [n] 0 in
  if es = [] then k else k ^ " " ^ mutable_fields es

let one_block cx es = Printf.sprintf "(to_any (%s))" (one_pattern cx (List.length es) es)

let bind_args cx es k =
  let n = stamp cx in
  let args = List.mapi (fun i e -> if Ffi_templates.is_name e then (e, None) else (Printf.sprintf "x%d_a%d" n i, Some e)) es in
  let binds = List.filter_map (fun (x, e) -> Option.map (fun e -> x ^ " = " ^ e) e) args in
  let text = k n (List.map fst args) in
  if binds = [] then text else Printf.sprintf "(let %s in %s)" (concat " and " binds) text

let rec build cx c es =
  match shape c.V.adt with
  | Ext name -> (
      match template (Ffi_templates.Build (name, c.index)) with
      | None -> Printf.sprintf "(con_%s (to_any (%s)))" name (pattern cx c es)
      | Some ps -> fill_template cx ps es)
  | Tagged _ -> Printf.sprintf "(to_any (%s))" (pattern ~fill:"(to_any ())" cx c es)
  | Untagged _ -> tuple es
  | Union -> one_block cx es

and dummy n i j = Printf.sprintf "x%d_f%d_%d" n i j

and outcome_arms ?rebind cx a live arms default n =
  let live = List.sort_uniq compare live in
  let arm i = List.find_opt (fun (c, _, _) -> c.V.index = i) arms in
  let field i j = match arm i with Some (_, vs, _) -> List.nth vs j | None -> dummy n i j in
  let built i = let c = V.ctor_at a i in build cx c (List.init c.V.arity (field i)) in
  let at i b = match rebind with None -> b | Some x -> Printf.sprintf "(let %s = %s in %s)" x (built i) b in
  let defaulted = List.filter (fun i -> arm i = None && List.mem i live) (List.init (List.length a.V.ctors) Fun.id) in
  let dflt, thunk =
    match default with
    | Some d when List.length defaulted > 1 ->
        let arg i = if rebind = None then "()" else built i in
        ((fun i -> Printf.sprintf "(x%d_d %s)" n (arg i)), fun t -> Printf.sprintf "(let x%d_d %s = %s in %s)" n (Option.value rebind ~default:"()") d t)
    | Some d -> ((fun i -> at i d), Fun.id)
    | None -> ((fun _ -> "(absurd ())"), Fun.id)
  in
  let body i = match arm i with Some (_, _, b) -> at i b | None -> if List.mem i live then dflt i else "(absurd ())" in
  (body, field, thunk)

and fill_template ?arms ?fname cx ps es =
  bind_args cx es (fun n names ->
    let body, field, thunk =
      match (arms, Option.bind fname Ffi.result_adt) with
      | Some k, _ -> k n
      | None, Some a -> outcome_arms cx a [] (List.map (fun c -> let fs = List.init c.V.arity (dummy n c.V.index) in (c, fs, build cx c fs)) a.V.ctors) None n
      | None, None -> ((fun _ -> assert false), (fun _ _ -> assert false), Fun.id) in
    thunk ("(" ^ Ffi_templates.fill ps ~temp:(Printf.sprintf "x%d_t%d" n) ~field ~body ~arg:(List.nth names) ^ ")"))

let field_match cx c target body =
  let ty, k, rest = match shape c.V.adt with
    | Tagged ns when wide ns -> (type_name cx ns, wide_ctor cx ns, " | _ -> absurd ()")
    | Tagged ns -> ((if List.length ns > 1 then "yes " ^ narrow cx ns [ c.V.index ] else type_name cx ns), ctor_at cx ns c.V.index, "")
    | Union -> let ns = [ c.V.arity ] in (type_name cx ns, ctor_at cx ns 0, "")
    | Untagged _ | Ext _ -> assert false in
  let r = Printf.sprintf "r%d" (stamp cx) in
  Printf.sprintf "(match (of_any %s : %s) with %s %s -> %s%s)" target ty k r (body r) rest

let field_write cx c target stores =
  let imm, barred = List.partition (fun (_, m, _) -> m && !V.use_externs) stores in
  let offset = match shape c.V.adt with Tagged ns when wide ns -> 1 | _ -> 0 in
  let raw = List.map (fun (i, _, s) -> Printf.sprintf "Array.unsafe_set (of_any %s : int array) %d (of_any %s : int)" target (i + offset) s) imm in
  let barred = if barred = [] then [] else [ field_match cx c target (fun r -> concat "; " (List.map (fun (i, _, s) -> Printf.sprintf "%s.f%d <- %s" r i s) barred)) ] in
  concat "; " (barred @ raw)

let field_read cx c i target = field_match cx c target (fun r -> Printf.sprintf "%s.f%d" r i)

(* A fresh block holding [target]'s fields, [stores] in place of theirs (a `cell-write` or an invocation on a
   cell at `many`, section 37). *)
let field_copy cx c target stores =
  if c.V.arity = 0 then build cx c [] else
  let field r i f = match List.find_opt (fun (j, _, _) -> j = i) stores with Some (_, _, s) -> s | None -> r ^ "." ^ f in
  field_match cx c target (fun r -> build cx c (List.mapi (field r) (fields c)))

let cell_block cx c es =
  assert (List.exists (fun k -> k.V.cid = c.V.cid) c.V.adt.ctors);
  build cx c es

(* A match over [a]'s constructors: [arms] pair each constructor with its field names and body, [live] the
   discriminants that can occur, which narrows a tagged type so OCaml drops the others; an extern value is
   unwrapped one level first. *)
let dispatch cx a live scrut arms default =
  let cases pat = concat " " (List.map (fun (c, vs, body) -> Printf.sprintf "| %s -> %s" (pat c vs) body) arms) in
  let templated = match shape a with Ext name -> template (Ffi_templates.Match name) | _ -> None in
  let scrut = match shape a with Ext name when templated = None -> Printf.sprintf "(des_%s %s)" name scrut | _ -> scrut in
  match templated with
  | Some ps ->
      let n = stamp cx in
      let body, field, thunk = outcome_arms cx a live arms default n in
      let s, bind = if Ffi_templates.is_name scrut then (scrut, Fun.id) else (Printf.sprintf "x%d" n, fun t -> Printf.sprintf "(let x%d = %s in %s)" n scrut t) in
      bind (thunk ("(" ^ Ffi_templates.fill ps ~scrut:(fun () -> s) ~temp:(Printf.sprintf "x%d_t%d" n) ~field ~body ^ ")"))
  | None ->
  match plain_shape a with
  | Ext _ -> assert false
  | Tagged ns ->
      let live = List.sort_uniq compare live in
      let ty = if List.length live < List.length ns && not (wide ns) then "yes " ^ narrow cx ns live else type_name cx ns in
      let default = if wide ns && default = None then Some "(absurd ())" else default in
      let body = cases (pattern cx) ^ match default with Some d -> " | _ -> " ^ d | None -> "" in
      Printf.sprintf "(match (of_any %s : %s) with %s)" scrut ty (if body = "" then "_ -> ." else body)
  | Untagged _ -> (match arms with [ (_, vs, body) ] -> untuple vs scrut body | [] -> Option.get default | _ -> assert false)
  | Union ->
      (match arms with
      | [ (_, vs, body) ] ->
          Printf.sprintf "(match (of_any %s : %s) with %s -> %s)" scrut
            (type_name cx [List.length vs]) (one_pattern cx (List.length vs) vs) body
      | [] -> Option.value default ~default:"(absurd ())"
      | _ -> assert false)

let add_fill cx s = cx.fills := s :: !(cx.fills)
let add_let cx name e = Buffer.add_string cx.out (Printf.sprintf "let %s : Obj.t = %s\n" name e)

let rec fill_chunks k = function
  | [] -> []
  | fills ->
      let part keep = List.filteri (fun i _ -> keep (i < 100)) fills in
      Printf.sprintf "let[@inline never] fill_%d () =\n  %s\nlet () = fill_%d ()" k (concat ";\n  " (part Fun.id)) k :: fill_chunks (k + 1) (part not)

let text = function Heap k -> Printf.sprintf "heap.(%d)" k | Imm n -> Printf.sprintf "(to_any (%d))" n | Text s -> s
let ident ids key = Ffi_core.slots_lookup ids (Ffi_core.Cast.cast key)
let identify ids key = match ident ids key with Some i -> i | None -> Ffi_core.slots_add ids key
let key = function V.VExt (_, (Array a)) -> Obj.repr a | V.VExt (_, Bytes b) -> Obj.repr b | V.VExt (_, Slots t) -> Obj.repr t | v -> Obj.repr v
let learn cx v k = Hashtbl.replace cx.known (identify cx.ids (key v)) k
let recall cx v = Option.bind (ident cx.ids (key v)) (Hashtbl.find_opt cx.known)

let alloc cx kind =
  let sized b n = Printf.sprintf "%d %d " b n in
  let text b s = Buffer.add_string cx.texts s; sized b (String.length s) in
  Buffer.add_string cx.allocs
    (match kind with
    | KArray n -> sized 0 n | KBytes s -> text 1 s | KStr s -> text 2 s | KNumber s -> text 3 s
    | KThunk e ->
        let k = match Hashtbl.find_opt cx.kinds e with Some k -> k | None -> let k = Hashtbl.length cx.kinds in Hashtbl.add cx.kinds e k; k in
        string_of_int (k + 4) ^ " ");
  incr cx.size;
  !(cx.size) - 1

let intern cx key kind fill =
  match Hashtbl.find_opt cx.interned key with
  | Some k -> k
  | None -> let k = alloc cx kind in Hashtbl.add cx.interned key k; fill k; k

let vacant = "(to_any ())"
let ( @> ) xs rest = List.rev_append (List.rev xs) rest

let store cx dest field r =
  let leaf e = intern cx (KThunk e) (KThunk vacant) (fun k -> add_fill cx (Printf.sprintf "heap.(%d) <- %s" k e)) in
  let imm, src = match r with Imm n -> (1, n) | Heap k -> (0, k + 1) | Text e -> (0, leaf e + 1) in
  Buffer.add_string cx.stores (Printf.sprintf "%d %d %d " dest (2 * field + imm) src)

let rec value cx v =
  let results = ref [] in
  let push r = results := r :: !results in
  let rec pop n acc = if n = 0 then acc else match !results with r :: rs -> results := rs; pop (n - 1) (r :: acc) | [] -> assert false in
  let rec run = function
    | [] -> ()
    | Visit v :: rest -> run (visit cx push v @> rest)
    | Store (k, f) :: rest -> store cx k f (List.hd (pop 1 [])); run rest
    | Build (n, mk) :: rest -> push (Text (mk (List.map text (pop n [])))); run rest
    | Share v :: rest ->
        incr cx.shared;
        let name = Printf.sprintf "shared_%d" !(cx.shared) in
        add_let cx name (text (List.hd (pop 1 [])));
        learn cx v (Named (Text name));
        push (Text name);
        run rest
  in
  run [ Visit v ];
  text (List.hd !results)

and visit cx push v =
  match recall cx v with
  | Some (Named r) -> push r; []
  | seen ->
      let share tasks = if seen = None then (learn cx v Once; tasks) else tasks @> [ Share v ] in
      let leaf s = push (Text s); share [] in
      let word n = push (Imm n); [] in
      let built vs mk = share (List.rev (Build (List.length vs, mk) :: List.rev_map (fun v -> Visit v) vs)) in
      let entry k = learn cx v (Named (Heap k)); push (Heap k) in
      let heap kind fields =
        let k = alloc cx kind in
        entry k;
        List.concat_map (fun (f, v) -> [ Visit v; Store (k, f) ]) fields in
      let interned kind = entry (intern cx kind kind ignore); [] in
      let from off vs = List.rev (snd (List.fold_left (fun (i, acc) v -> (i + 1, (i + off, v) :: acc)) (0, []) vs)) in
      let tuple = function [] -> word 0 | [ v ] -> [ Visit v ] | vs -> heap (KArray (List.length vs)) (from 1 vs) in
      match v with
      | V.VExt (_, Bytes b) -> heap (KBytes (Bytes.to_string b)) []
      | V.VExt (_, Slots t) -> heap (KThunk "to_any (Ffi_core.slots_new ())") (Array.fold_right (fun k acc -> (0, Obj.magic k) :: acc) (Ffi_core.slots_keys t) [])
      | V.VExt (_, Array a) -> heap (KArray (Array.length a)) (from 1 (Array.to_list a))
      | V.VCtor (c, vs) -> (
          match shape c.adt with
          | Union | Tagged _ ->
              let off = match shape c.adt with Tagged ns when wide ns -> 2 | _ -> 1 in
              heap (KThunk (cell_block cx c (List.init (Array.length vs) (fun _ -> vacant)))) (from off (Array.to_list vs))
          | Untagged _ -> tuple (Array.to_list vs)
          | Ext _ -> built (Array.to_list vs) (build cx c))
      | V.VTuple vs -> tuple vs
      | V.VHandle (x, r, m, v) -> built [ v ] (fun es -> Printf.sprintf "(to_any (%s, %s))" (handle x r m) (List.hd es))
      | V.VWord n when Z.fits_int n && Z.sign n >= 0 -> word (Z.to_int n)
      | V.VWord n -> interned (KNumber (Z.to_string n))
      | V.VExt (_, Slice (s, o, l)) -> interned (KStr (String.sub s o l))
      | V.VExt (_, Raw r) -> leaf ("(to_any " ^ raw (value cx) r ^ ")")
      | V.VCtorFn c -> leaf (var c.cid)
      | V.VMatchable adt -> leaf (match shape adt with
          | Ext _ ->
              let arms = List.map (fun c -> let fs = fields c in (c, fs, "(to_any (" ^ pattern cx c fs ^ "))")) adt.ctors in
              "(to_any (fun held -> " ^ dispatch cx adt (List.init (List.length adt.ctors) Fun.id) "held" arms None ^ "))"
          | _ -> "m_plain")
      | V.VFn cl -> leaf ("(to_any " ^ closure cx cl ^ ")")
      | V.VToken -> word 0
and closure cx cl =
  match List.assq_opt cl !(cx.closures) with
  | Some name -> name
  | None ->
      let env = Lazy.force cl.env in
      let peers = IntMap.fold (fun _ v acc -> match v with V.VFn c when c.env == cl.env && not (List.memq c acc) -> c :: acc | _ -> acc) env [] in
      let peers = if List.memq cl peers then peers else cl :: peers in
      let n = List.length !(cx.closures) in
      let named = List.mapi (fun i c -> (c, Printf.sprintf "cl%d_%s" (n + i) (sanitize c.V.fn.fname))) peers in
      cx.closures := named @ !(cx.closures);
      let texts = List.map (fun (c, name) -> fn cx { capture = env; locals = [] } name c.V.fn) named in
      Buffer.add_string cx.out ("let rec " ^ concat "\nand " texts ^ "\n");
      List.assq cl named

and define cx x v =
  let top = x < 0 || IntMap.mem x cx.env.values in
  match if top then Hashtbl.find_opt cx.defined x else List.assq_opt v !(cx.captured) with
  | Some name -> name
  | None ->
      let e = value cx v in
      let name = if top then var x else Printf.sprintf "%s_%d" (var x) (List.length !(cx.captured)) in
      add_let cx name e;
      if top then Hashtbl.replace cx.defined x name else cx.captured := (v, name) :: !(cx.captured);
      learn cx v (Named (Text name));
      name

and fn cx scope name f =
  let body =
    match f.V.impl with
    | Some _ when !V.use_externs -> (
        match template (Ffi_templates.Fn f.fname) with
        | Some ps -> fill_template ~fname:f.fname cx ps (List.map var f.params)
        | None ->
            let view label ctor =
              let a = (Program.ctor cx.env ctor).V.adt in
              let arms = List.map (fun c -> let fs = fields c in c,fs,"Ffi_core." ^ pattern_at c.V.cname fs) a.ctors in
              Printf.sprintf "~%s:(fun v -> %s) " label (dispatch cx a (List.init (List.length a.ctors) Fun.id) "v" arms None) in
            let extra = match f.fname with
              | "flatten" -> view "rope" "REmpty" ^ "~slice:of_any ~z:of_any ~str:to_any "
              | "list-to-array" -> view "list" "Nil"
              | "array-new" -> "~blank:(to_any ()) "
              | _ -> "" in
            let call = Printf.sprintf "Ffi_core.%s %s%s" (sanitize f.fname) extra (args (List.map (fun p -> "(of_any " ^ var p ^ ")") f.params)) in
            "(to_any (" ^ call ^ "))")
    | _ -> expr cx scope f.body
  in
  Printf.sprintf "%s %s : Obj.t = %s" name (params (List.map var f.params)) body

and head cx scope f =
  let f = match f with V.CVar x -> V.CVar (V.resolve x) | f -> f in
  let captured x = if List.mem_assoc x scope.locals then None else IntMap.find_opt x scope.capture in
  match f with
  | V.CVar x when List.mem_assoc x scope.locals -> `Fn (var x, List.assoc x scope.locals)
  | V.CVar x -> (
      match captured x with
      | Some (V.VCtorFn c) -> `Ctor c
      | Some (V.VFn cl) -> (
          match (cl.fn.impl, template (Ffi_templates.Fn cl.fn.fname)) with
          | Some _, Some ps when !V.use_externs -> `Inline (cl.fn.fname, ps)
          | _ -> `Fn (closure cx cl, List.length cl.fn.params))
      | _ -> `Dyn)
  | V.CConst (V.VCtorFn c) -> `Ctor c
  | _ -> `Dyn

and bound cx scope ids rhs body =
  if ids = [] then Printf.sprintf "(let _ = %s in %s)" (expr cx scope rhs) (expr cx scope body) else untuple (List.map var ids) (expr cx scope rhs) (expr cx scope body)

and expr cx scope code = match code with
  | V.CVar x when x < 0 -> define cx x (Hashtbl.find V.literal_values x)
  | V.CVar x when V.resolve x <> x -> expr cx scope (V.CVar (V.resolve x))
  | V.CVar x when List.mem_assoc x scope.locals -> "(to_any " ^ var x ^ ")"
  | V.CVar x -> (
      match IntMap.find_opt x scope.capture with
      | None -> var x
      | Some (V.VFn cl) -> "(to_any " ^ closure cx cl ^ ")"
      | Some v -> define cx x v)
  | V.CConst v -> value cx v
  | V.CErased -> "(to_any ())"
  (* Each entry that is not a name is bound before the tuple is built: ocamlopt (4.14.1 here; the issue
     reports 5.x too) fails with `Selection.size_expr` when a call it inlines puts an unused one-field
     block inside a tuple's field, https://github.com/ocaml/ocaml/issues/15154. *)
  | V.CValues cs -> (match List.map (expr cx scope) cs with [ e ] -> e | es -> bind_args cx es (fun _ -> tuple))
  | V.CApp (f, es, cc) -> (
      let es = List.map (expr cx scope) es in
      match (cc, head cx scope f) with
      | V.Ctor, `Ctor c -> build cx c es
      | _, `Inline (fname, ps) -> fill_template ~fname cx ps es
      | _, `Fn (name, arity) when arity = List.length es -> Printf.sprintf "(%s %s)" name (args es)
      | _ -> Printf.sprintf "((of_any %s : %s) %s)" (expr cx scope f) (arrows (List.length es)) (args es))
  | V.CLet ([ x ], (V.CApp (f, es, _) as rhs), (V.CMatch ({ scrut = V.CVar y; shape = V.Known a; _ } as m) as body)) when V.resolve y = x -> (
      match head cx scope f with
      | `Inline (fname, ps) when Ffi_templates.outcomes ps && List.memq a (Option.to_list (Ffi.result_adt fname)) ->
          let arms = List.map (fun (i, ids, body) -> (V.ctor_at a i, List.map var ids, expr cx scope body)) m.branches in
          fill_template ~arms:(outcome_arms ~rebind:(var x) cx a m.live arms (Option.map (expr cx scope) m.default)) ~fname cx ps (List.map (expr cx scope) es)
      | _ -> bound cx scope [ x ] rhs body)
  | V.CLet (ids, rhs, body) -> bound cx scope ids rhs body
  | V.CLetRec (fns, body) ->
      let scope = { scope with locals = List.map (fun (x, f) -> (x, List.length f.V.params)) fns @ scope.locals } in
      Printf.sprintf "(let rec %s in %s)" (concat " and " (List.map (fun (x, f) -> fn cx scope (var x) f) fns)) (expr cx scope body)
  | V.CMatch m ->
      let scrut = expr cx scope m.scrut in
      let a, scrut =
        match m.shape with
        | V.Known a -> (a, scrut)
        | V.Held (code, a) -> (a, Printf.sprintf "((of_any %s : Obj.t -> Obj.t) %s)" (expr cx scope code) scrut)
      in
      dispatch cx a m.live scrut (List.map (fun (i, ids, body) -> (V.ctor_at a i, List.map var ids, expr cx scope body)) m.branches) (Option.map (expr cx scope) m.default)
  | V.CCellAlloc (c, ss) -> cell_block cx c (List.map (expr cx scope) ss)
  | V.CCellRead (k, i, c) -> field_read cx k i (expr cx scope c)
  | V.CCellCopy (k, c, ss) -> field_copy cx k (expr cx scope c) (List.map (fun (i, m, s) -> i, m, expr cx scope s) ss)
  | V.CCellWrite (k, c, ss) ->
      let name = Printf.sprintf "cell%d" (stamp cx) in
      let ss = List.map (fun (i, m, s) -> i, m, expr cx scope s) ss in
      let stores = match field_write cx k name ss with "" -> "" | w -> w ^ "; " in
      Printf.sprintf "(let %s = %s in %s%s)" name (expr cx scope c) stores name
  | V.CWorldDo c -> Printf.sprintf "(driver.Driver_core.perform world %s)" (expr cx scope c)
  | V.CPrim (Special.SettledValue, [ h ]) -> Printf.sprintf "(let (_, _, _, v) = (of_any %s : %s) in v)" (expr cx scope h) handle_ty
  | V.CPrim (Special.SettledMult, [ h; e; m; u ]) ->
      Printf.sprintf "(match (of_any %s : %s) with (_, _, Ffi_core.Erased, _) -> %s | (_, _, Ffi_core.Many, _) -> %s | _ -> %s)" (expr cx scope h) handle_ty (expr cx scope e) (expr cx scope m) (expr cx scope u)
  | V.CPrim (Special.SlotEq, [ a; b; none; some ]) -> Printf.sprintf "(if %s == %s then %s else %s)" (expr cx scope a) (expr cx scope b) (expr cx scope some) (expr cx scope none)
  | V.CPrim (Special.SettledErase, [ h ]) ->
      Printf.sprintf "(to_any (let (x, r, _, _) = (of_any %s : %s) in (x, r, Ffi_core.Erased, to_any ())))" (expr cx scope h) handle_ty
  | V.CPrim (Special.SettledType, [ h ]) ->
      Printf.sprintf "(to_any (match (of_any %s : %s) with (x, Ffi_core.MintedIs, _, _) -> (x, Ffi_core.MintedType, Ffi_core.Erased, to_any ()) | _ -> (%s, to_any ())))" (expr cx scope h) handle_ty (handle !Term.type_entry MintedIs Erased)
  | V.CPrim (p, _) -> Printf.sprintf "(failwith %s)" (quote ("`" ^ Special.name p ^ "` reached with no macro world"))
  | V.CAbsurd -> "(absurd ())"

let collect env items =
  let adts = ref [] and defined = Hashtbl.create 64 in
  let adt a = if not (List.memq a !adts) then adts := a :: !adts in
  let seen = Ffi_core.slots_new () in
  let rec walk = function
    | [] -> ()
    | v :: rest when ident seen v <> None -> walk rest
    | v :: rest ->
        ignore (Ffi_core.slots_add seen v);
        walk (match v with
          | V.VCtor (c, vs) -> adt c.adt; Array.to_list vs @ rest
          | V.VTuple vs -> vs @ rest
          | V.VExt (adt_, Array a) -> adt adt_; Array.fold_right List.cons a rest
          | V.VExt (adt_, Slots t) -> adt adt_; Array.fold_right (fun k acc -> Obj.magic k :: acc) (Ffi_core.slots_keys t) rest
          | V.VExt (a, Raw r) -> adt a; handles rest r
          | V.VExt (a, _) -> adt a; rest
          | V.VCtorFn c -> adt c.adt; rest
          | V.VMatchable a -> adt a; rest
          | V.VHandle (_, _, _, v) -> v :: rest
          | V.VFn _ | V.VToken | V.VWord _ -> rest)
  and handles acc = function Ffi_core.Handle (_, _, _, _, v) -> Obj.obj v :: acc | List (_, rs) -> List.fold_left handles acc rs | _ -> acc
  and value v = walk [ v ]
  and code c =
    (match c with V.CConst v -> value v | V.CCellAlloc (c, _) -> adt c.adt | V.CLetRec (fs, _) -> List.iter (fun (_, f) -> code f.V.body) fs | _ -> ());
    List.iter code (V.subcodes c)
  in
  IntMap.iter (fun _ v -> value v) env.Env.values;
  Hashtbl.iter (fun _ v -> value v) V.literal_values;
  List.iter (function Env.Final (v, _, _) -> value v | Env.Native (_, v, a) -> adt a; value v | Env.Fns fs -> List.iter (fun (_, f) -> code f.V.body) fs) items;
  let adts = List.rev !adts in
  List.iter (fun a -> List.iter (fun c -> Hashtbl.replace defined c.V.cid (var c.cid)) a.V.ctors) adts;
  let closures =
    List.concat_map
      (function
        | Env.Fns fs -> List.filter_map (fun (x, _) -> match IntMap.find_opt x env.values with Some (V.VFn cl) -> Some (cl, var x) | _ -> None) fs
        | Env.Final _ | Env.Native _ -> [])
      items
  in
  { env; adts; shapes = ref []; defined; captured = ref []; ids = Ffi_core.slots_new (); known = Hashtbl.create 64; kinds = Hashtbl.create 16; allocs = Buffer.create 256; texts = Buffer.create 256; size = ref 0; stores = Buffer.create 1024; interned = Hashtbl.create 64; shared = ref 0; closures = ref closures; out = Buffer.create 4096; fills = ref []; actions = Buffer.create 1024; shows = ref []; words = Buffer.create 256; narrows = ref []; temps = ref 0 }

let heap cx =
  let kinds = List.sort compare (Hashtbl.fold (fun e k acc -> (k, "(fun () -> " ^ e ^ ")") :: acc) cx.kinds []) in
  Printf.sprintf "let heap : Obj.t array = Ffi_core.heap_alloc [| %s |] %s %s" (concat "; " (List.map snd kinds)) (quote (Buffer.contents cx.texts)) (quote (Buffer.contents cx.allocs))

let all a = List.init (List.length a.V.ctors) Fun.id

(* The type of each shape met, the extern types' unwraps and wraps, and every constructor as its builder. *)
let types cx =
  let builder c =
    let fs = fields c in
    Printf.sprintf "let %s : Obj.t = %s" (var c.V.cid) (Printf.sprintf "(to_any (fun %s : Obj.t -> %s))" (params fs) (build cx c fs))
  in
  let extern a = match shape a with Ext name -> Some (List.assoc name externs) | _ -> None in
  let builders = List.concat_map (fun a -> List.map builder a.V.ctors) cx.adts in
  let narrow ((ns, live), name) =
    let decl i n =
      let idx = if List.mem i live then "yes" else "no" in
      if n = 0 then Printf.sprintf "%s : %s %s" (ctor_at cx ns i) idx name else Printf.sprintf "%s : %s -> %s %s" (ctor_at cx ns i) (mutable_payload n) idx name
    in
    Printf.sprintf "type _ %s = %s" name (concat " | " (List.mapi decl ns))
  in
  let decl ns =
    let ctor i n = if n = 0 then Some (ctor_at cx ns i) else if wide ns then None else Some (ctor_at cx ns i ^ " of " ^ mutable_payload n) in
    let shared = if wide ns then [ Printf.sprintf "%s of { d : int; %s }" (wide_ctor cx ns) (payload_fields (widest ns)) ] else [] in
    Printf.sprintf "%s = %s" (type_name cx ns) (concat " | " (List.filter_map Fun.id (List.mapi ctor ns) @ shared)) in
  concat "\n"
    (List.rev_map narrow !(cx.narrows)
    @ [ (match !(cx.shapes) with [] -> "" | shapes -> "type " ^ concat "\nand " (List.map decl shapes)) ]
    @ List.filter_map extern cx.adts
    @ builders)

(* A Nat as a Z.t: its own integer under the FFI, else the Peano chain counted down one constructor at a time. *)
let nat_z cx =
  let a = (Program.ctor cx.env "Zero").V.adt in
  match shape a with
  | Ext _ -> "(fun (v : Obj.t) -> (of_any v : Z.t))"
  | _ ->
      let arms = [ (Program.ctor cx.env "Zero", [], "n"); (Program.ctor cx.env "Succ", [ "p" ], "(go (Z.succ n) p)") ] in
      Printf.sprintf "(let rec go n (v : Obj.t) = %s in go Z.zero)" (dispatch cx a (all a) "v" arms None)

(* The printer for a literal type, which prints the literal its value reads back from (Literal.spell): a Char and
   a U8 are their Nat (section 33), so neither is unwrapped first. *)
let literal_show cx ty =
  let named name = match (ty, Env.lookup { cx.env with Env.scope = cx.env.Env.prelude } (Reader.Src name)) with App (Var t, []), Some p -> t = p | _ -> false in
  let string_body () =
    let a = (Program.ctor cx.env "SNil").V.adt in
    match shape a with
    | Ext _ -> "(let (s, o, l) = (of_any v : Ffi_core.slice) in Ffi_core.lit_string (String.sub s o l))"
    | _ ->
        let cons = Printf.sprintf "(Buffer.add_char b (Char.chr (Z.to_int (%s c))); go r)" (nat_z cx) in
        let arms = [ (Program.ctor cx.env "SNil", [], "()"); (Program.ctor cx.env "SCons", [ "c"; "r" ], cons) ] in
        Printf.sprintf "(let b = Buffer.create 16 in let rec go (v : Obj.t) = %s in go v; Ffi_core.lit_string (Buffer.contents b))" (dispatch cx a (all a) "v" arms None)
  in
  if named "Nat" then Some (Printf.sprintf "(Z.to_string (%s v))" (nat_z cx))
  else if named "Char" then Some (Printf.sprintf "(Ffi_core.lit_char (Z.to_int (%s v)))" (nat_z cx))
  else if named "String" then Some (string_body ())
  else None

let hole = "(Ffi_core.Leaf \"_\")"

exception Refined

let var_count t = fold_vars (fun _ n t -> match t with Var _ -> n + 1 | _ -> n) 0 0 t
let is_type env x = equal (Env.type_of env x) Prelude.type_term
let show_key cx hs ty = map_vars (fun _ t -> match t with Var x when not (IntMap.mem x cx.env.entries) -> Var (-1) | t -> t) 0 (abstract hs ty)
let known cx key = Option.map (fun (_, name, _, _) -> name) (List.find_opt (fun (k, _, _, _) -> equal k key) !(cx.shows))
let applied name printers = if printers = [] then name else Printf.sprintf "(%s)" (String.concat " " (name :: printers))

let rec show cx env holes stack ty =
  let ty = Env.canon env ty in
  match ty with
  | Var h when Option.join (List.assoc_opt h holes) <> None -> Option.get (List.assoc h holes)
  | _ ->
  let hs = List.rev (fold_vars (fun _ acc t -> match t with Var x when List.mem_assoc x holes && not (List.mem x acc) -> x :: acc | _ -> acc) 0 [] ty) in
  let call name = applied name (List.filter_map (fun h -> List.assoc h holes) hs) in
  let key = show_key cx hs ty and n = var_count ty in
  match known cx key with
  | Some name -> call name
  | None ->
      let grown = match key with App (Var t, _) -> List.exists (function App (Var t', _), m -> t = t' && m < n | _ -> false) stack | _ -> false in
      match if grown then general cx env holes stack ty else None with
      | Some e -> e
      | None -> call (generate cx env hs key n stack ty)

and general cx env holes stack ty =
  match ty with
  | App ((Var t as head), args) -> (
      match Env.type_of env t with
      | TyCtor ps -> (
          let saved = !(cx.shows) in
          let env', fids = Elab.open_tele env ps in
          let pattern = App (head, List.map (fun x -> Var x) fids) in
          let key = show_key cx fids pattern in
          match match known cx key with Some name -> name | None -> generate cx env' fids key (var_count pattern) stack pattern with
          | exception Refined -> cx.shows := saved; None
          | name -> Some (applied name (List.concat (List.map2 (fun x a -> if is_type env' x then [ show cx env holes stack a ] else []) fids args))))
      | _ -> None)
  | _ -> None

and generate cx env hs key n stack ty =
      let params = List.filter (is_type env) hs in
      let holes = List.map (fun h -> (h, Option.map (Printf.sprintf "p%d") (find_index (( = ) h) params))) hs in
      let stack = (key, n) :: stack in
      let name = Printf.sprintf "show_%d" (List.length !(cx.shows)) and body = ref "" in
      cx.shows := (key, name, List.length params, body) :: !(cx.shows);
      let named tid = try Elab.listed_ctors env Reader.nowhere tid with Env.Error _ -> [] in
      let adt_of tid = match named tid with (_, ct) :: _ -> List.find_opt (fun a -> a == ct.V.adt) cx.adts | [] -> None in
      (* one arm: the constructor's name over its fields, an erased one printing as `_` and taking no binder
         (section 45). The shared Ffi_core.render joins them, so `$` reads the same here as in the
         interpreter rather than being decided again. *)
      let branch tid a c =
        match Elab.listed_entry (named tid) c with None -> None | Some cid ->
        match
          let tele, ret = Elab.ctor_type env Reader.nowhere cid in
          let env', fids = Elab.open_tele env tele in
          (tele, fids, Env.merge_opens (Env.unify_force (Env.forcing env') (instantiate (List.rev_map (fun x -> Var x) fids) ret) ty))
        with
        | exception (Env.Contradiction _ | Env.Error _ | Not_found) -> None
        | _, _, env' when List.exists (fun h -> not (equal (Env.canon env' (Var h)) (Var h))) hs -> raise Refined
        | tele, fids, env' ->
        try
          let rec args i acc = function
            | [] -> []
            | ((_ : entry), x) :: rest when (Env.entry env' x).mult = Erased -> Printf.sprintf "(fun () -> %s)" hole :: args i ("\"_\"" :: acc) rest
            | (e, x) :: rest ->
                let word, i = match e.place with
                  | Some (SlotOf (Bound k)) -> (List.nth acc k, i)
                  | Some p ->
                      ((match (Env.entry env (Elab.location_var env Reader.nowhere p)).state with
                        | Settled v ->
                            let name = Printf.sprintf "word_%d" (stamp cx) in
                            Buffer.add_string cx.words (Printf.sprintf "let %s : Obj.t ref = ref (to_any ())\n" name);
                            add_fill cx (Printf.sprintf "%s := (%s)" name (value cx v));
                            "!" ^ name
                        | Hypothetical -> "(to_any ())"), i)
                  | None -> (Printf.sprintf "f%d" i, i + 1) in
                Printf.sprintf "(fun () -> %s %s)" (show cx env' holes stack (Env.type_of env' x)) word :: args i (word :: acc) rest
          in
          let text = Printf.sprintf "(Ffi_core.Node (%s, [ %s ]))" (quote c.V.cname) (concat "; " (args 0 [] (List.combine tele fids))) in
          ignore a;
          Some (c, fields c, text)
        with Env.Contradiction _ | Env.Error _ | Not_found -> None
      in
      (body :=
         match literal_show cx ty with
         | Some text -> Printf.sprintf "(Ffi_core.Leaf %s)" text
         | None -> (
         match ty with
         | Cell _ -> hole
         | t when equal t Prelude.slot_term -> hole
         | App (Var tid, _) -> (
             match adt_of tid with
             | None -> hole
             | Some a ->
                 (* the tag where there is one, else the sole non-phantom constructor; a union with several has
                    no way to choose and prints `_` (section 45) *)
                 let arms = if a.V.tagged then List.filter_map (branch tid a) a.V.ctors
                            else match a.V.ctors with [ c ] -> Option.to_list (branch tid a c) | _ -> [] in
                 if arms = [] then hole
                 else dispatch cx a (List.map (fun (c, _, _) -> c.V.index) arms) "v" arms (Some hole))
         | _ -> hole));
      name

(* The driver's operations on the prelude's values, each direct (lib/driver_core.ml); a String held as the
   FFI's slice converts to and from the host's string directly. *)
let host_conversions =
  "~str_of_host:(fun s -> to_any ((s, 0, String.length s) : Ffi_core.slice)) ~str_to_slice:(fun v -> (of_any v : Ffi_core.slice)) "
let nat_conversion = "~nat_to_z:(fun v -> (of_any v : Z.t)) ~nat_of_z:to_any "
let apply_ocaml =
  "(fun (k : Obj.t) xs -> if xs = [] then (of_any k : unit -> Obj.t) () else List.fold_left (fun f (x : Obj.t) -> (of_any f : Obj.t -> Obj.t) x) k xs)"
let driver cx confined =
  let c = Program.ctor cx.env in
  let lam fs body = Printf.sprintf "(fun %s -> %s)" (params fs) body in
  let make n = let fs = fields (c n) in if fs = [] then build cx (c n) [] else lam fs (build cx (c n) fs) in
  let un n arm = let a = (c n).adt in lam [ "v" ] (dispatch cx a (all a) "v" (List.map (fun ct -> let fs = fields ct in (ct, fs, arm ct fs)) a.V.ctors) None) in
  let option n = un n (fun ct fs -> if ct.V.cname = n then Printf.sprintf "(Some (%s))" (concat ", " fs) else "None") in
  let field n = un n (fun _ fs -> List.hd fs) in
  let variant ct fs = Printf.sprintf "(Driver_core.%s%s)" ct.V.cname (if fs = [] then "" else " (" ^ concat ", " fs ^ ")") in
  let ops =
    [ ("zero", make "Zero"); ("succ", make "Succ"); ("pred", option "Succ");
      ("u8", make "MkU8"); ("un_u8", field "MkU8"); ("char", make "MkChar"); ("un_char", field "MkChar");
      ("snil", make "SNil"); ("scons", make "SCons"); ("un_str", option "SCons"); ("un_list", option "Cons"); ("un_pair", un "MkPair" (fun _ fs -> Printf.sprintf "(%s)" (concat ", " fs))); ("un_some", option "Some");
      ("some", make "Some"); ("none", make "None"); ("ok", make "Ok"); ("fail", make "Fail"); ("unit", make "MkUnit");
      ("cons", make "Cons"); ("nil", make "Nil"); ("pair", make "MkPair");
      ("is_file", make "IsFile"); ("is_dir", make "IsDir"); ("is_other", make "IsOther"); ("missing", make "Missing");
      ("changed", make "Changed"); ("unchanged", make "Unchanged"); ("mk_usage", "(to_any " ^ make "MkUsage" ^ ")"); ("mk_exited", "(to_any " ^ make "MkExited" ^ ")");
      ("un_job", un "MkExecJob" (fun _ fs -> Printf.sprintf "(%s)" (concat ", " fs))); ("exec_results", make "MkExecResults");
      ("request", un "WriteOut" variant); ("step", un "Exit" variant);
      ("is_start", un "Start" (fun ct _ -> string_of_bool (ct.V.cname = "Start")));
      ("apply", apply_ocaml) ]
  in
  let host = (match shape (c "SNil").V.adt with Ext "String" -> host_conversions | _ -> "")
             ^ (match shape (c "Zero").V.adt with Ext "Nat" -> nat_conversion | _ -> "") in
  Printf.sprintf "let driver = Driver_core.make %s{ %s }\n" host (concat "; " (List.map (fun (k, v) -> "Driver_core." ^ k ^ " = " ^ v) ops))
  ^ Printf.sprintf {|let flush_to oc s o l = output_substring oc s o l; flush oc
let world = { Driver_core.read_rest = (fun () -> In_channel.input_all stdin); read_line = (fun () -> In_channel.input_line stdin); out = flush_to stdout; err = flush_to stderr; args = List.tl (Array.to_list Sys.argv); env = Sys.getenv_opt; envs = Driver_core.host_envs; cwd = Sys.getcwd; exit; print = print_endline; exec = true; fence = ref Driver_core.unconfined; limit = ref None; used = ref 0 }
let world = Driver_core.start %s world
let print_final = Driver_core.print world
let run_program = driver.run_program world
let run_main = driver.run_main world
|} (if confined then Printf.sprintf "%s %s %s %b %b" (quotes !reads) (quotes !writes) (match !output_bytes with Some b -> "(Some " ^ quote b ^ ")" | None -> "None") !with_env !with_exec else "[] [] None true true")

let item cx = function
  | Env.Fns fns ->
      let text = concat "\nand " (List.map (fun (x, f) -> fn cx { capture = cx.env.values; locals = [] } (var x) f) fns) in
      Buffer.add_string cx.out ("let rec " ^ text ^ "\n")
  | Env.Final (v, ty, path) ->
      let text =
        match (v, Program.final cx.env ty) with
        (* a bare constructor prints `_`, as the type-directed printer gives it (section 45) *)
        | V.VCtorFn _, Program.Plain -> "print_final \"_\""
        | _, kind -> (
            let e = value cx v in
            match kind with
            | Program.Main -> Printf.sprintf "run_main %s" e
            | Program -> Printf.sprintf "exit (run_program %s)" e
            | Thunk t -> Printf.sprintf "print_final (Ffi_core.render (%s ((of_any %s : unit -> Obj.t) ())))" (show cx cx.env [] [] t) e
            | Plain -> Printf.sprintf "print_final (Ffi_core.render (%s %s))" (show cx cx.env [] [] ty) e)
      in
      Buffer.add_string cx.actions (Printf.sprintf "let () = source := %s; %s\n" (quote path) text)
  | Env.Native (i, v, a) ->
      let arms = List.map (fun c -> (c, [], Printf.sprintf "print_int %d" c.V.index)) a.V.ctors in
      Buffer.add_string cx.actions (Printf.sprintf "let () = if Sys.argv.(1) = \"%d\" then let v = (of_any %s : unit -> Obj.t) () in %s\n" i (value cx v) (dispatch cx a (all a) "v" arms None))

let emit ?(confined = true) env items =
  let cx = collect env items in
  List.iter (item cx) items;
  let driver = if Program.prelude_opt env "Exit" = None then "let print_final = print_endline" else driver cx confined in
  let shows = List.rev_map (fun (_, name, n, body) -> Printf.sprintf "%s %s(v : Obj.t) : Ffi_core.shown = %s" name (String.concat "" (List.init n (Printf.sprintf "(p%d : Obj.t -> Ffi_core.shown) "))) !body) !(cx.shows) in
  let types = types cx in
  concat "\n"
    [ "[@@@warning \"-a\"]";
      "[@@@alert \"-all\"]";
      "module Ffi_core = struct\n" ^ Ffi_core_source.source ^ "\nend";
      "module Driver_core = struct\n" ^ Driver_core_source.source ^ "\nend";
      "open Ffi_core.Cast";
      "let source = ref \"-\"\nlet absurd () = prerr_endline (!source ^ \": runtime error: absurd code reached\"); exit 1";
      "type yes = Yes_ and no = No_\nlet m_plain : Obj.t = to_any (fun (v : Obj.t) : Obj.t -> v)";
      types;
      driver;
      Buffer.contents cx.words;
      (if shows = [] then "" else "let rec " ^ concat "\nand " shows);
      heap cx;
      Buffer.contents cx.out;
      concat "\n" (fill_chunks 0 (List.rev !(cx.fills)));
      Printf.sprintf "let () = Ffi_core.heap_fill heap %s" (quote (Buffer.contents cx.stores));
      Buffer.contents cx.actions ]

(* A native-compute compiles its functions once, beside the run-position functions so far, runs each by its
   index, as many at once as the host has processors, and answers the discriminant each run prints. *)
let () =
  Elab.native := fun env fs ->
    let ml = emit ~confined:false env (List.filter (function Env.Fns _ -> true | _ -> false) (List.rev !Env.trace) @ List.mapi (fun i (v, a) -> Env.Native (i, v, a)) fs) in
    let exited what = function
      | Ok (0, out, _) -> Ok out
      | Ok (code, out, err) -> Stdlib.Error (Printf.sprintf "%s exited with code %d\n%s%s" what code out err)
      | Stdlib.Error m -> Stdlib.Error m in
    let answer r = Result.bind (exited "the compiled function" r) (fun out -> Option.to_result ~none:("the compiled function printed " ^ out) (int_of_string_opt out)) in
    let run dir =
      let file = Filename.concat dir in
      Program.write_file (file "main.ml") ml;
      Result.map
        (fun _ -> List.map answer (Program.exec_all (Lazy.force Program.processors) (List.mapi (fun i _ -> (file "main", [ string_of_int i ], Program.host_envs (), None, "")) fs)))
        (exited "ocamlfind" (Program.compile false dir (file "main"))) in
    let rec fresh rng =
      let dir = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "sleight%08x.native" (Random.State.bits rng)) in
      match Unix.mkdir dir 0o700 with () -> dir | exception Unix.Unix_error (Unix.EEXIST, _, _) -> fresh rng in
    let explained f = try f () with (Unix.Unix_error _ | Sys_error _) as e -> Stdlib.Error (Driver_core.explain e) in
    explained @@ fun () ->
    let dir = fresh (Random.State.make_self_init ()) in
    let result = explained (fun () -> run dir) in
    (try Array.iter (fun f -> Sys.remove (Filename.concat dir f)) (Sys.readdir dir); Sys.rmdir dir with Sys_error _ -> ());
    result
