; self/base.sl -- foundations for the self-hosted compiler (self/README.md): booleans, orders and
; their decisions, Nat/Char/String helpers over the prelude's externs, Nat identifiers and a trie map over them, a
; trie map keyed by names, list helpers and a rope of output chunks. Everything here is plain Sleight checked
; by the reference interpreter; nothing is settled design.

(def-fns _ $ (many not : (many (Bool) b) -> (many (Bool) r))
  (match many b _ ((BTrue) (BFalse)) ((BFalse) (BTrue))))

(def-fns _ $ (many list-rev-onto : (erased Type A) (subterm many (List A) xs) (many (List A) acc) -> (many (List A) r))
  (match many xs _
    ((Nil _) acc)
    ((Cons _ x rest) (tail $ list-rev-onto _ rest $ Cons _ x acc))))

(def-fns _ $ (many list-rev : (erased Type A) (many (List A) xs) -> (many (List A) r))
  (list-rev-onto _ xs $ Nil _))

; ---- Nat

(def-fns _ $ (many cmp-index : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b) (many (Cmp T R a b) c) -> (many (Nat) i))
  (match many c _ ((CLt _ _ _ _ _) 0) ((CEq _ _ _) 1) ((CGt _ _ _ _ _) 2)))

(def-fns _ $ (many cmp-is-lt : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b) (many (Cmp T R a b) c) -> (many (Bool) r))
  (match many c _ ((CLt _ _ _ _ _) (BTrue)) (else (BFalse))))

(def-fns _ $ (many nat-lt : (many (Nat) a) (many (Nat) b) -> (many (Bool) r))
  (cmp-is-lt _ _ _ _ $ nat-cmp a b))

(def-fns _ $ (many is-same : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b) (many (EqDec T R a b) e) -> (many (Bool) r))
  (match many e _ ((Equal _ _ _) (BTrue)) ((Unequal _ _ _ _ _) (BFalse))))

(def-fns _ $ (many nat-eqb : (many (Nat) a) (many (Nat) b) -> (many (Bool) r))
  (is-same _ _ _ _ $ nat-eq a b))

(def-fns _ $ (many nat-pred : (many (Nat) n) -> (many (Nat) m))
  (match many n _ ((Zero) (Zero)) ((Succ k) k)))

(def-fns _ $ (many nat-sub : (many (Nat) a) (many (Nat) b) -> (many (Nat) c))
  (let-match many (lt-dec b (Succ a)) (Yes _ _ _ _ le)
    ((No _ _ _ _ _) (Zero)))
  (let ((many c) (erased _)) (sub a b le))
  c)

(def-fns _ $ (many nat-is-zero : (many (Nat) n) -> (many (Bool) r))
  (match many n _ ((Zero) (BTrue)) ((Succ _) (BFalse))))

; ---- Char and String

(def-fns _ $ (many char-code : (many (Char) c) -> (many (Nat) n))
  (let-match many c (MkChar u))
  (let-match many u (MkU8 k _))
  k)

(def-fns _ $ (many char-eqb : (many (Char) a) (many (Char) b) -> (many (Bool) r))
  (is-same _ _ _ _ $ char-eq a b))

; code in [lo, hi]
(def-fns _ $ (many char-between : (many (Char) c) (many (Char) lo) (many (Char) hi) -> (many (Bool) r))
  (let-match many (char-lt-dec c lo) (No _ _ _ _ _) ((Yes _ _ _ _ _) (BFalse)))
  (match many (char-lt-dec hi c) _ ((Yes _ _ _ _ _) (BFalse)) ((No _ _ _ _ _) (BTrue))))

(def-fns _ $ (erased u8-u62 : (erased (Nat) k) (erased (Lt k u8-modulus) p) -> (erased (Lt k u62-modulus) q))
  (lt-trans _ _ _ p u8-below-u62))

(def-fns _ $ (many char-minus : (many (Char) a) (many (Char) b) -> (many (Nat) d) (erased (Lt d u62-modulus) pd))
  (let-match many a (MkChar ua))
  (let-match many ua (MkU8 ka pa))
  (let-match many b (MkChar ub))
  (let-match many ub (MkU8 kb pb))
  (let-match many (u62-lt-dec ka kb (u8-u62 _ pa) (u8-u62 _ pb)) (No _ _ _ _ le) ((Yes _ _ _ _ _) (values (Zero) u62-modulus-pos)))
  (let ((many d) (erased _) (erased pd)) (u62-sub ka kb (u8-u62 _ pa) (le-lt-succ _ _ le)))
  (values d pd))

(def-fns _ $ (many rope-str at flatten : (many (Rope) r) -> (many (String) s))
  (let ((many s) (erased _)) (delegate (flatten r)))
  s)

(def-fns _ $ (many str-eqb : (many (String) a) (many (String) b) -> (many (Bool) r))
  (is-same _ _ _ _ $ str-eq a b))

(def-fns _ $ (many str-is-empty : (many (String) s) -> (many (Bool) r))
  (match many s _ ((SNil) (BTrue)) ((SCons _ _) (BFalse))))

(def-fns _ $ (many str-cat : (many (String) a) (many (String) b) -> (many (String) c))
  (str-append a b))

(def-fns _ $ (many str-cat3 : (many (String) a) (many (String) b) (many (String) c) -> (many (String) d))
  (str-append a $ str-append b c))

(def-fns _ $ (many str-after : (subterm many (String) p) (many (String) s) -> (many (Maybe $ String) r))
  (let-match many p (SCons c prest) ((SNil) (Some _ s)))
  (let-match many s (SCons d srest) ((SNil) (None _)))
  (match many (char-eqb d c) _ ((BTrue) (tail $ str-after prest srest)) ((BFalse) (None _))))

(def-fns _ $ (many str-starts : (many (String) p) (many (String) s) -> (many (Bool) r))
  (match many (str-after p s) _ ((Some _ _) (BTrue)) ((None _) (BFalse))))

(def-fns _ $ (many str-contains : (subterm many (String) s) (many (String) p) -> (many (Bool) r))
  (let-match many (str-starts p s) (BFalse) ((BTrue) (BTrue)))
  (let-match many s (SCons _ rest) ((SNil) (BFalse)))
  (tail $ str-contains rest p))

(def-fns _ $ (many str-until-onto : (many (Rope) acc) (subterm many (String) s) (many (Char) code) -> (many (String) before) (many (Maybe $ String) after))
  (let-match many s (SCons c rest) ((SNil) (values (rope-str acc) (None _))))
  (match many (char-eqb c code) _
    ((BTrue) (values (rope-str acc) (Some _ rest)))
    ((BFalse) (tail (str-until-onto (RCat acc $ RChar c) rest code)))))

(def-fns _ $ (many str-until : (many (String) s) (many (Char) code) -> (many (String) before) (many (Maybe $ String) after))
  (str-until-onto (REmpty) s code))

(def-fns _ $ (many str-split-fuel : (subterm many (Nat) fuel) (many (String) s) (many (Char) code) (many (List $ String) acc) -> (many (List $ String) r))
  (let ((many b) (many a)) (str-until s code))
  (let ((many acc2)) (Cons _ b acc))
  (let-match many a (Some _ rest) ((None _) (list-rev _ acc2)))
  (match many fuel _
    ((Zero) (list-rev _ acc2))
    ((Succ f) (tail $ str-split-fuel f rest code acc2))))

(def-fns _ $ (many split-on : (many (String) s) (many (Char) code) -> (many (List $ String) r))
  (let ((many n) (erased _)) (str-length s))
  (str-split-fuel n s code $ Nil _))

(def-fns _ $ (many nat-list-eq : (subterm many (List $ Nat) a) (many (List $ Nat) b) -> (many (Bool) r))
  (match many a _
    ((Nil _) (match many b _ ((Nil _) (BTrue)) ((Cons _ _ _) (BFalse))))
    ((Cons _ x rest) (match many b _ ((Nil _) (BFalse)) ((Cons _ y rest2) (and (nat-eqb x y) $ tail $ nat-list-eq rest rest2))))))

(def-fns _ $ (many spell-nats-onto : (many (Rope) acc) (subterm many (List $ Nat) ns) -> (many (String) s))
  (let-match many ns (Cons _ n rest) ((Nil _) (rope-str acc)))
  (tail $ spell-nats-onto (RCat acc $ RCat (RStr " ") $ RStr $ nat-str n) rest))

; A shape as the FFI's error messages spell it, its arities separated by spaces.
(def-fns _ $ (many spell-nats : (subterm many (List $ Nat) ns) -> (many (String) s))
  (let-match many ns (Cons _ n rest) ((Nil _) ""))
  (spell-nats-onto (RStr $ nat-str n) rest))

(def-fns _ $ (many all-digits : (subterm many (String) s) -> (many (Bool) r))
  (match many s _
    ((SNil) (BTrue))
    ((SCons c rest) (and (char-between c #\0 #\9) $ tail $ all-digits rest))))

(def-fns _ $ (many is-reserved-name : (many (String) s) -> (many (Bool) r))
  (str-starts "__" s))

(def-adts $ (LitKind : -> Type)
  enum
  (many LName : -> (LitKind))
  (many LNumeral : -> (LitKind))
  (many LChar : -> (LitKind)))

(def-fns _ $ (many classify : (many (String) s) -> (many (LitKind) k))
  (let-match many s (SCons c rest) ((SNil) (LName)))
  (let-match many (all-digits s) (BFalse) ((BTrue) (LNumeral)))
  (match many (and (char-eqb c #\#) $ match many rest (((Bool) _)) ((SNil) (BFalse)) ((SCons c2 _) (char-eqb c2 #\\))) _
    ((BTrue) (LChar))
    ((BFalse) (LName))))

; A numeral or a #\c character literal, which no name may spell (section 1, ASSUMPTIONS 51).
(def-fns _ $ (many is-literal-name : (many (String) s) -> (many (Bool) r))
  (match many (classify s) _ ((LName) (BFalse)) (else (BTrue))))

(def-fns _ $ (many parse-nat : (many (String) s) -> (many (Nat) n))
  (match many (str-nat s) _ ((Some _ n) n) ((None _) 0)))

(def-fns _ $ (many is-hex : (many (Char) c) -> (many (Bool) r))
  (or (char-between c #\0 #\9) $ or (char-between c #\a #\f) $ char-between c #\A #\F))

(let ((many sixteen-dec)) (lt-dec (Zero) 16))
(comptime-match many sixteen-dec (Yes _ _ sda sdb sixteen-positive))
(let ((many m256) (erased sixteen-squared)) (mul 16 16))
(comptime-match many (nat-eq m256 u8-modulus) (Equal _ _ _))
(let ((many s16) (erased ten-six)) (add 10 6))
(comptime-match many (nat-eq s16 16) (Equal _ _ _))

(def-fns _ $ (erased digits-byte : (erased (Nat) a b x v) (erased (Lt a 16) pa) (erased (Lt b 16) pb) (erased (Mul a 16 x) mx) (erased (Add x b v) av) -> (erased (Lt v u8-modulus) l))
  (let ((erased x2) (erased a16)) (add x 16))
  (lt-le-trans v x2 u8-modulus (add-lt-mono x b 16 v x2 av a16 pb)
    (mul-le-mono (Succ a) 16 16 x2 u8-modulus (LtS a 16 pa) (MulSucc a 16 x x2 mx a16) sixteen-squared)))

(def-adts $ (Nibble : -> Type)
  enum newtype
  (many MkNibble : (many (Nat) n) (erased (Lt n 16) p) -> (Nibble)))

(def-fns _ $ (many range-digit : (many (Nat) k) (erased (Lt k u62-modulus) pk) (many (Nat) lo) (erased (Lt lo u62-modulus) plo)
    (many (Nat) width) (erased (Lt width u62-modulus) pw) (many (Nat) off) (erased (Nat) top) (erased (Add off width top) aw) (erased (Lt top (Succ 16)) ptop)
    -> (many (Maybe $ Nibble) r))
  (let-match many (u62-lt-dec k lo pk plo) (No _ _ _ _ ge) ((Yes _ _ _ _ _) (None _)))
  (let ((many x) (erased _) (erased px)) (u62-sub k lo pk (le-lt-succ _ _ ge)))
  (let-match many (u62-lt-dec x width px pw) (Yes _ _ _ _ xw) ((No _ _ _ _ _) (None _)))
  (let ((many d) (erased ad)) (add off x))
  (Some _ $ MkNibble d (lt-le-trans d top 16 (add-lt-mono off x width d top ad aw xw) ptop)))

(let ((erased b48)) (u8-u62 _ (prove-literal-lt 48 u8-modulus)))
(let ((erased b97)) (u8-u62 _ (prove-literal-lt 97 u8-modulus)))
(let ((erased b65)) (u8-u62 _ (prove-literal-lt 65 u8-modulus)))
(let ((erased b10)) (u8-u62 _ (prove-literal-lt 10 u8-modulus)))
(let ((erased b6)) (u8-u62 _ (prove-literal-lt 6 u8-modulus)))
(let ((erased ten-top)) (lt-weaken _ _ (prove-literal-lt 10 16)))

(def-fns _ $ (many hex-digit : (many (Char) c) -> (many (Nibble) d))
  (let-match many c (MkChar u))
  (let-match many u (MkU8 k q))
  (let ((erased pk)) (u8-u62 _ q))
  (let-match many (range-digit k pk 48 b48 10 b10 (Zero) _ (AddZero 10) ten-top) (None _) ((Some _ d) d))
  (let-match many (range-digit k pk 97 b97 6 b6 10 _ ten-six (lt-succ 16)) (None _) ((Some _ d) d))
  (match many (range-digit k pk 65 b65 6 b6 10 _ ten-six (lt-succ 16)) _ ((Some _ d) d) ((None _) (MkNibble (Zero) sixteen-positive))))

(def-fns _ $ (many byte-of-nibbles : (many (Nibble) hi) (many (Nibble) lo) -> (many (Char) c))
  (let-match many hi (MkNibble a pa))
  (let-match many lo (MkNibble b pb))
  (let ((many x) (erased mx)) (mul a 16))
  (let ((many v) (erased av)) (add x b))
  (MkChar $ MkU8 v (digits-byte a b x v pa pb mx av)))

(def-fns _ $ (many char-lit-body : (many (String) s) -> (many (String) body))
  (let-match many s (SCons _ rest) ((SNil) (SNil)))
  (match many rest _ ((SNil) (SNil)) ((SCons _ rest2) rest2)))

; The character #\c, #\space, #\newline, #\tab or #\xHH spells, or None where the literal is malformed.
(def-fns _ $ (many char-lit-code : (many (String) s) -> (many (Maybe $ Char) n))
  (let ((many body)) $ char-lit-body s)
  (match many (str-cmp body "space") _
    ((CEq _ _ _) (Some _ #\space))
    (else
      (match many (str-cmp body "newline") _
        ((CEq _ _ _) (Some _ #\newline))
        (else
          (match many (str-cmp body "tab") _
            ((CEq _ _ _) (Some _ #\tab))
            (else
              (let-match many body (SCons c rest) ((SNil) (None _)))
              (let-match many rest (SCons h1 rest2) ((SNil) (Some _ c)))
              (let-match many rest2 (SCons h2 rest3) ((SNil) (None _)))
              (match many (and (char-eqb c #\x) $ and (is-hex h1) $ and (is-hex h2) $ str-is-empty rest3) _
                ((BTrue) (Some _ $ byte-of-nibbles (hex-digit h1) (hex-digit h2)))
                ((BFalse) (None _))))))))))

; What is wrong with a literal's spelling, if anything (lib/literal.ml's classify).
(def-fns _ $ (many literal-error : (many (String) s) -> (many (Maybe $ String) r))
  (match many (classify s) _
    ((LName) (None _))
    ((LNumeral)
      (let-match many s (SCons c rest) ((SNil) (None _)))
      (match many (and (char-eqb c #\0) $ not $ str-is-empty rest) _
        ((BTrue) (Some _ $ str-cat s " has a leading zero"))
        ((BFalse) (None _))))
    ((LChar)
      (match many (char-lit-code s) _
        ((Some _ _) (None _))
        ((None _) (Some _ $ str-cat "malformed character literal " s))))))

; An Sleight name as an OCaml identifier fragment: letters and digits kept, anything else an underscore.
(def-fns _ $ (many sanitize-char : (many (Char) c) -> (many (Char) r))
  (let ((many ok)) (or (char-between c #\0 #\9)
                    $ or (char-between c #\A #\Z) $ char-between c #\a #\z))
  (match many ok _ ((BTrue) c) ((BFalse) #\_)))

(def-fns _ $ (many sanitize-onto : (many (Rope) acc) (subterm many (String) s) -> (many (Rope) r))
  (let-match many s (SCons c rest) ((SNil) acc))
  (tail $ sanitize-onto (RCat acc $ RChar $ sanitize-char c) rest))

(def-fns _ $ (many sanitize : (many (String) s) -> (many (String) r))
  (rope-str $ sanitize-onto (REmpty) s))

; ---- IdMap: a persistent trie keyed by the halves of a Nat (the prelude's Half)

(def-adts
  ((IdMap : (Type V) -> Type)
    enum
    (many MEmpty : (erased Type V) -> (IdMap V))
    (many MNode : (erased Type V) (many (Maybe V) here) (many (IdMap V) one) (many (IdMap V) two) -> (IdMap V))))

; A lookup's evidence: the key's halves lead to the value, or to an empty map or an empty slot.
(def-adts
  ((MapsTo : (Type V) ((Nat) k) (V v) ((IdMap V) m) -> Type)
    enum
    (many MTHere : (erased Type V) (erased V v) (erased (IdMap V) one) (erased (IdMap V) two) -> (MapsTo V (Zero) v $ MNode V (Some V v) one two))
    (many MT1 : (erased Type V) (erased (Nat) k) (erased (Nat) d) (erased (Double k d) dd) (erased V v) (erased (Maybe V) here) (erased (IdMap V) one) (erased (IdMap V) two) (erased (MapsTo V k v one) p)
       -> (MapsTo V (Succ d) v $ MNode V here one two))
    (many MT2 : (erased Type V) (erased (Nat) k) (erased (Nat) d) (erased (Double k d) dd) (erased V v) (erased (Maybe V) here) (erased (IdMap V) one) (erased (IdMap V) two) (erased (MapsTo V k v two) p)
       -> (MapsTo V (Succ (Succ d)) v $ MNode V here one two)))
  ((Absent : (Type V) ((Nat) k) ((IdMap V) m) -> Type)
    enum
    (many ABEmpty : (erased Type V) (erased (Nat) k) -> (Absent V k $ MEmpty V))
    (many ABHere : (erased Type V) (erased (IdMap V) one) (erased (IdMap V) two) -> (Absent V (Zero) $ MNode V (None V) one two))
    (many AB1 : (erased Type V) (erased (Nat) k) (erased (Nat) d) (erased (Double k d) dd) (erased (Maybe V) here) (erased (IdMap V) one) (erased (IdMap V) two) (erased (Absent V k one) p)
       -> (Absent V (Succ d) $ MNode V here one two))
    (many AB2 : (erased Type V) (erased (Nat) k) (erased (Nat) d) (erased (Double k d) dd) (erased (Maybe V) here) (erased (IdMap V) one) (erased (IdMap V) two) (erased (Absent V k two) p)
       -> (Absent V (Succ (Succ d)) $ MNode V here one two)))
  ((Lookup : (Type V) ((Nat) k) ((IdMap V) m) -> Type)
    enum
    (many Hit : (erased Type V) (erased (Nat) k) (erased (IdMap V) m) (many V v) (erased (MapsTo V k v m) p) -> (Lookup V k m))
    (many Miss : (erased Type V) (erased (Nat) k) (erased (IdMap V) m) (erased (Absent V k m) p) -> (Lookup V k m))))

(def-fns _ $ (many idmap-get : (erased Type V) (many (Nat) k) (subterm many (IdMap V) m) -> (many (Lookup V k m) r))
  (let-match many m (MNode _ here one two) ((MEmpty _) (Miss _ _ _ $ ABEmpty _ k)))
  (match many (nat-halve k) _
    ((HZ) (match many here _ ((None _) (Miss _ _ _ $ ABHere _ one two)) ((Some _ v) (Hit _ _ _ v $ MTHere _ v one two))))
    ((H1 k1 d dd)
      (let ((many r)) (tail $ idmap-get _ k1 one))
      (let ((erased _) (erased c)) $ match erased r (((Lookup V k m) r2) ((Coercible (Shared) (Lookup V k1 one) r (Shared) (Lookup V k m) r2) c))
        ((Hit _ _ _ v p) (values (Hit _ _ _ v $ MT1 _ k1 d dd v here one two p) (coercible-ctor (Shared) Hit V V k1 k one m (coercible-refl (Shared) v) p $ MT1 _ k1 d dd v here one two p)))
        ((Miss _ _ _ p) (values (Miss _ _ _ $ AB1 _ k1 d dd here one two p) (coercible-ctor (Shared) Miss V V k1 k one m p $ AB1 _ k1 d dd here one two p))))
      (coerce r c))
    ((H2 k1 d dd)
      (let ((many r)) (tail $ idmap-get _ k1 two))
      (let ((erased _) (erased c)) $ match erased r (((Lookup V k m) r2) ((Coercible (Shared) (Lookup V k1 two) r (Shared) (Lookup V k m) r2) c))
        ((Hit _ _ _ v p) (values (Hit _ _ _ v $ MT2 _ k1 d dd v here one two p) (coercible-ctor (Shared) Hit V V k1 k two m (coercible-refl (Shared) v) p $ MT2 _ k1 d dd v here one two p)))
        ((Miss _ _ _ p) (values (Miss _ _ _ $ AB2 _ k1 d dd here one two p) (coercible-ctor (Shared) Miss V V k1 k two m p $ AB2 _ k1 d dd here one two p))))
      (coerce r c))))

; A value a map holds is a subterm of it, for a recursion that continues into it.
(def-fns _ $ (erased mapsto-subterm : (erased Type V) (erased (Nat) k) (erased V v) (erased (IdMap V) m) (subterm erased (MapsTo V k v m) p) ->
    (erased (Subterm V v (IdMap V) m) s))
  (match erased p _
    ((MTHere _ _ _ _) (prove-subterm v m))
    ((MT1 _ _ _ _ _ _ one _ q) (subterm-trans (mapsto-subterm _ _ _ _ q) $ prove-subterm one m))
    ((MT2 _ _ _ _ _ _ _ two q) (subterm-trans (mapsto-subterm _ _ _ _ q) $ prove-subterm two m))))

(def-adts
  ((NodeView : (Type V) ((IdMap V) m) ((Maybe V) here) ((IdMap V) one) ((IdMap V) two) -> Type)
    enum
    (many NvEmpty : (erased Type V) -> (NodeView V (MEmpty V) (None V) (MEmpty V) (MEmpty V)))
    (many NvNode : (erased Type V) (erased (Maybe V) here) (erased (IdMap V) one two) -> (NodeView V (MNode V here one two) here one two)))
  ((SetAt : (Type V) ((Nat) k) (V v) ((IdMap V) m) ((IdMap V) m2) -> Type)
    enum
    (many SaHere : (erased Type V) (erased V v) (erased (IdMap V) m one two) (erased (Maybe V) here) (erased (NodeView V m here one two) nv)
       -> (SetAt V (Zero) v m (MNode V (Some V v) one two)))
    (many SaOne : (erased Type V) (erased (Nat) k d) (erased (Double k d) dd) (erased V v) (erased (IdMap V) m one two one2) (erased (Maybe V) here)
       (erased (NodeView V m here one two) nv) (erased (SetAt V k v one one2) p) -> (SetAt V (Succ d) v m (MNode V here one2 two)))
    (many SaTwo : (erased Type V) (erased (Nat) k d) (erased (Double k d) dd) (erased V v) (erased (IdMap V) m one two two2) (erased (Maybe V) here)
       (erased (NodeView V m here one two) nv) (erased (SetAt V k v two two2) p) -> (SetAt V (Succ (Succ d)) v m (MNode V here one two2)))))

(def-fns _ $ (many idmap-set-at : (erased Type V) (subterm many (Nat) k) (many V v) (many (IdMap V) m) -> (many (IdMap V) r) (erased (SetAt V k v m r) q))
  (let ((many here) (many one) (many two) (erased nv)) $ match many m (((Maybe V) h) ((IdMap V) o) ((IdMap V) t) ((NodeView V m h o t) nv))
    ((MEmpty _) (values (None _) (MEmpty _) (MEmpty _) (NvEmpty _)))
    ((MNode _ h o t) (values h o t (NvNode _ h o t))))
  (match many (nat-halve k) _
    ((HZ) (values (MNode _ (Some _ v) one two) (SaHere _ v m one two here nv)))
    ((H1 k1 d dd)
      (let ((many r1) (erased p)) (notail $ idmap-set-at _ (subterm (lt-subterm k1 k $ double-lt k1 d dd)) k1 v one))
      (values (MNode _ here r1 two) (SaOne _ k1 d dd v m one two r1 here nv p)))
    ((H2 k1 d dd)
      (let ((many r1) (erased p)) (notail $ idmap-set-at _ (subterm (lt-subterm k1 k $ lt-weaken k1 (Succ d) $ double-lt k1 d dd)) k1 v two))
      (values (MNode _ here one r1) (SaTwo _ k1 d dd v m one two r1 here nv p)))))

(def-fns _ $ (many idmap-set : (erased Type V) (subterm many (Nat) k) (many V v) (many (IdMap V) m) -> (many (IdMap V) r))
  (let ((many r) (erased _)) (idmap-set-at _ k v m))
  r)

(def-fns _ $ (many idmap-mem : (erased Type V) (many (Nat) k) (many (IdMap V) m) -> (many (Bool) r))
  (match many (idmap-get _ k m) _ ((Miss _ _ _ _) (BFalse)) ((Hit _ _ _ _ _) (BTrue))))

(def-fns _ $ (many idmap-of-list : (erased Type V) (subterm many (List V) xs) (many (Nat) k) (many (IdMap V) acc) -> (many (IdMap V) r))
  (let-match many xs (Cons _ x rest) ((Nil _) acc))
  (tail $ idmap-of-list _ rest (Succ k) $ idmap-set _ k x acc))

(def-fns _ $ (many idmap-prefix : (erased Type V) (many (IdMap V) m) (subterm many (Nat) n) (many (List V) acc) -> (many (List V) r))
  (let-match many n (Succ k) ((Zero) acc))
  (tail $ idmap-prefix _ m k $ match many (idmap-get _ k m) (((List V) _)) ((Hit _ _ _ v _) (Cons _ v acc)) ((Miss _ _ _ _) acc)))

(def-fns _ $ (erased walk-enter : (erased (Nat) ka kb a b fuel) (erased (Add (Succ ka) (Succ kb) a) sk) (erased (Add a b fuel) s) ->
    (erased (Nat) nb f) (erased (Add (Succ kb) b nb) t) (erased (Add ka nb f) u) (erased (Lt f fuel) lt))
  (let-match erased sk (AddSucc _ _ a1 sk1))
  (let-match erased s (AddSucc _ _ f1 s1))
  (let ((erased nb) (erased t) (erased u)) (add-reassoc ka (Succ kb) b a1 f1 sk1 s1))
  (values nb f1 t u (lt-succ f1)))

(def-fns _ $ (erased walk-resume : (erased (Nat) b fuel a2 b2) (erased (Add (Zero) b fuel) s) (erased (Add (Succ a2) b2 b) s2) ->
    (erased (Nat) f) (erased (Add a2 b2 f) t) (erased (Lt f fuel) lt))
  (let-match erased s (AddZero _))
  (let-match erased s2 (AddSucc _ _ f t))
  (values f t (lt-succ f)))

(def-adts $ (IdWeight : (Type V) ((IdMap V) m) ((Nat) n) -> Type)
  enum
  (many IwEmpty : (erased Type V) -> (IdWeight V (MEmpty V) (Zero)))
  (many IwNode : (erased Type V) (erased (Maybe V) here) (erased (IdMap V) one two) (erased (Nat) a b n)
     (erased (IdWeight V one a) p) (erased (IdWeight V two b) q) (erased (Add (Succ a) (Succ b) n) s) -> (IdWeight V (MNode V here one two) n)))

(def-fns _ $ (erased idmap-weight : (erased Type V) (subterm erased (IdMap V) m) -> (erased (Nat) n) (erased (IdWeight V m n) p))
  (let-match erased m (MNode _ here one two) ((MEmpty _) (values (Zero) (IwEmpty _))))
  (let ((erased a) (erased p)) (idmap-weight _ one))
  (let ((erased b) (erased q)) (idmap-weight _ two))
  (let ((erased n) (erased s)) (add (Succ a) (Succ b)))
  (values n (IwNode _ here one two a b n p q s)))

(def-adts $ (PairFrames : (Type V) ((Nat) n) -> Type)
  enum
  (many PfTop : (erased Type V) -> (PairFrames V (Zero)))
  (many PfPush : (erased Type V) (many (IdMap V) m) (many (Nat) a b) (erased (Nat) wa wb n) (erased (IdWeight V m wa) p)
     (many (PairFrames V wb) up) (erased (Add (Succ wa) wb n) s) -> (PairFrames V n)))

(def-fns _ $ (many idmap-pairs-go : (erased Type V) (subterm erased (Nat) fuel) (many (IdMap V) m) (many (Nat) a) (many (Nat) b) (erased (Nat) wa wb)
    (erased (IdWeight V m wa) p) (many (PairFrames V wb) frames) (erased (Add wa wb fuel) s) (many (List $ Pair (Nat) V) acc) -> (many (List $ Pair (Nat) V) r))
  (let-match many m (MNode _ here one two)
    ((MEmpty _)
      (let-match erased p (IwEmpty _))
      (let-match many frames (PfPush _ m2 a2 b2 wa2 wb2 _ p2 up s2) ((PfTop _) acc))
      (let ((erased f) (erased t) (erased lt)) (walk-resume wb fuel wa2 wb2 s s2))
      (tail $ idmap-pairs-go _ (subterm (lt-subterm f fuel lt)) f m2 a2 b2 wa2 wb2 p2 up t acc)))
  (let-match erased p (IwNode _ _ _ _ ka kb _ pk pr sk))
  (let ((erased nb) (erased f) (erased t) (erased u) (erased lt)) (walk-enter ka kb wa wb fuel sk s))
  (let ((many a2)) $ nat-add a a)
  (let ((many (List $ Pair (Nat) V) acc2)) $ match many here _ ((None _) acc) ((Some _ v) (Cons _ (MkPair _ _ b v) acc)))
  (tail $ idmap-pairs-go _ (subterm (lt-subterm f fuel lt)) f one a2 (nat-add a b) ka nb pk (PfPush _ two a2 (nat-add a2 b) kb wb nb pr frames t) u acc2))

(def-fns _ $ (many idmap-pairs : (erased Type V) (subterm many (IdMap V) m) (many (Nat) a) (many (Nat) b) (many (List $ Pair (Nat) V) acc) -> (many (List $ Pair (Nat) V) r))
  (let ((erased n) (erased p)) (idmap-weight _ m))
  (idmap-pairs-go _ n m a b n (Zero) p (PfTop _) (add-zero-right n) acc))

(def-fns _ $ (erased append-nil-right : (subterm erased (String) s) -> (erased (Append s (SNil) s) p))
  (match erased s _
    ((SNil) (AppNil (SNil)))
    ((SCons c t) (AppCons c t (SNil) t (append-nil-right t)))))

(def-fns _ $ (erased append-unique : (erased (String) a b t u s) (erased (Nat) i)
    (subterm erased (Append a t s) p) (erased (StrLength a i) la) (erased (Append b u s) q) (erased (StrLength b i) lb) ->
    (erased (Eq (String) t u) e))
  (match erased p _
    ((AppNil _)
      (let-match erased la (SLenNil))
      (let-match erased lb (SLenNil))
      (let-match erased q (AppNil _))
      (Refl _ t))
    ((AppCons _ a1 _ s1 p1)
      (let-match erased la (SLenCons _ _ i1 la1))
      (let-match erased lb (SLenCons _ b1 _ lb1))
      (let-match erased q (AppCons _ _ _ _ q1))
      (append-unique a1 b1 t u s1 i1 p1 la1 q1 lb1))))

(def-fns _ $ (erased append-snoc : (erased (String) a t s) (erased (Char) c) (erased (Nat) i)
    (subterm erased (Append a (SCons c t) s) p) (erased (StrLength a i) la) ->
    (erased (String) a2) (erased (Append a2 t s) q) (erased (StrLength a2 (Succ i)) la2))
  (match erased p _
    ((AppNil _)
      (let-match erased la (SLenNil))
      (values (SCons c (SNil)) (AppCons c (SNil) t t (AppNil t)) (SLenCons c (SNil) (Zero) (SLenNil))))
    ((AppCons d a1 _ s1 p1)
      (let-match erased la (SLenCons _ _ i1 la1))
      (let ((erased a3) (erased q1) (erased l1)) (append-snoc a1 t s1 c i1 p1 la1))
      (values (SCons d a3) (AppCons d a3 t s1 q1) (SLenCons d a3 (Succ i1) l1)))))

(def-fns _ $ (erased prefix-lt : (erased (String) a t s) (erased (Nat) i len)
    (subterm erased (Append a t s) p) (erased (StrLength a i) la) (erased (StrLength s len) ls) ->
    (erased (Lt i (Succ len)) lt))
  (match erased p _
    ((AppNil _) (let-match erased la (SLenNil)) (LtZ len))
    ((AppCons _ a1 _ s1 p1)
      (let-match erased la (SLenCons _ _ i1 la1))
      (let-match erased ls (SLenCons _ _ len1 ls1))
      (LtS i1 (Succ len1) (prefix-lt a1 t s1 i1 len1 p1 la1 ls1)))))

; ---- NameMap: a persistent radix trie; an edge is its first character and the rest of its label

(def-adts
  ((NameMap : (Type V) -> Type)
    enum
    (many NMNode : (erased Type V) (many (Maybe V) here) (many (List $ NMKid V) kids) -> (NameMap V)))
  ((NMKid : (Type V) -> Type)
    enum
    (many MkKid : (erased Type V) (many (Char) c) (many (String) lab) (many (NameMap V) submap) -> (NMKid V))))

; A lookup's evidence: an edge for each step, its label a prefix of the name, then the value; or no edge for
; some character, a label the name does not start with, or an empty slot.
(def-adts
  ((KidIs : (Type V) ((Char) c) ((String) lab) ((NameMap V) submap) ((List $ NMKid V) kids) -> Type)
    enum
    (many KHere : (erased Type V) (erased (Char) c) (erased (String) lab) (erased (NameMap V) submap) (erased (List $ NMKid V) rest)
       -> (KidIs V c lab submap $ Cons (NMKid V) (MkKid V c lab submap) rest))
    (many KThere : (erased Type V) (erased (Char) c) (erased (String) lab) (erased (NameMap V) submap) (erased (NMKid V) k) (erased (List $ NMKid V) rest)
       (erased (KidIs V c lab submap rest) p) -> (KidIs V c lab submap $ Cons (NMKid V) k rest)))
  ((NoKid : (Type V) ((Char) c) ((List $ NMKid V) kids) -> Type)
    enum
    (many NKNil : (erased Type V) (erased (Char) c) -> (NoKid V c $ Nil $ NMKid V))
    (many NKLt : (erased Type V) (erased (Char) c) (erased (Char) d) (erased (String) lab) (erased (NameMap V) submap) (erased (List $ NMKid V) rest)
       (erased (CharLt c d) lt) (erased (NoKid V c rest) p) -> (NoKid V c $ Cons (NMKid V) (MkKid V d lab submap) rest))
    (many NKGt : (erased Type V) (erased (Char) c) (erased (Char) d) (erased (String) lab) (erased (NameMap V) submap) (erased (List $ NMKid V) rest)
       (erased (CharLt d c) gt) (erased (NoKid V c rest) p) -> (NoKid V c $ Cons (NMKid V) (MkKid V d lab submap) rest)))
  ((KidLookup : (Type V) ((Char) c) ((List $ NMKid V) kids) -> Type)
    enum
    (many KHit : (erased Type V) (erased (Char) c) (erased (List $ NMKid V) kids) (many (String) lab) (many (NameMap V) submap)
       (erased (KidIs V c lab submap kids) p) (erased (Subterm (NameMap V) submap (List $ NMKid V) kids) st) -> (KidLookup V c kids))
    (many KMiss : (erased Type V) (erased (Char) c) (erased (List $ NMKid V) kids) (erased (NoKid V c kids) p) -> (KidLookup V c kids)))
  ((NotPrefix : ((String) lab) ((String) name) -> Type)
    enum
    (many NPShort : (erased (String) lab) (erased (String) name) (erased (Nat) n) (erased (Nat) len)
       (erased (StrLength name n) ln) (erased (StrLength lab len) ll) (erased (Lt n len) lt) -> (NotPrefix lab name))
    (many NPDiff : (erased (String) lab) (erased (String) name) (erased (String) p) (erased (String) r) (erased (Nat) len)
       (erased (Append p r name) ap) (erased (StrLength p len) lp) (erased (StrLength lab len) ll) (erased (Apart (String) StrLt p lab) d)
       -> (NotPrefix lab name)))
  ((NMapsTo : (Type V) ((String) name) (V v) ((NameMap V) m) -> Type)
    enum
    (many NMHere : (erased Type V) (erased V v) (erased (List $ NMKid V) kids) -> (NMapsTo V (SNil) v $ NMNode V (Some V v) kids))
    (many NMStep : (erased Type V) (erased (Char) c) (erased (String) lab) (erased (String) name) (erased (String) rest) (erased V v)
       (erased (Maybe V) here) (erased (List $ NMKid V) kids) (erased (NameMap V) submap)
       (erased (KidIs V c lab submap kids) k) (erased (Append lab rest name) ap) (erased (NMapsTo V rest v submap) p)
       -> (NMapsTo V (SCons c name) v $ NMNode V here kids)))
  ((NAbsent : (Type V) ((String) name) ((NameMap V) m) -> Type)
    enum
    (many NAHere : (erased Type V) (erased (List $ NMKid V) kids) -> (NAbsent V (SNil) $ NMNode V (None V) kids))
    (many NANoKid : (erased Type V) (erased (Char) c) (erased (String) rest) (erased (Maybe V) here) (erased (List $ NMKid V) kids) (erased (NoKid V c kids) n)
       -> (NAbsent V (SCons c rest) $ NMNode V here kids))
    (many NADiverge : (erased Type V) (erased (Char) c) (erased (String) lab) (erased (String) name) (erased (Maybe V) here)
       (erased (List $ NMKid V) kids) (erased (NameMap V) submap) (erased (KidIs V c lab submap kids) k) (erased (NotPrefix lab name) np)
       -> (NAbsent V (SCons c name) $ NMNode V here kids))
    (many NAStep : (erased Type V) (erased (Char) c) (erased (String) lab) (erased (String) name) (erased (String) rest)
       (erased (Maybe V) here) (erased (List $ NMKid V) kids) (erased (NameMap V) submap)
       (erased (KidIs V c lab submap kids) k) (erased (Append lab rest name) ap) (erased (NAbsent V rest submap) p)
       -> (NAbsent V (SCons c name) $ NMNode V here kids)))
  ((NLookup : (Type V) ((String) name) ((NameMap V) m) -> Type)
    enum
    (many NHit : (erased Type V) (erased (String) name) (erased (NameMap V) m) (many V v) (erased (NMapsTo V name v m) p) -> (NLookup V name m))
    (many NMiss : (erased Type V) (erased (String) name) (erased (NameMap V) m) (erased (NAbsent V name m) p) -> (NLookup V name m))))

(def-fns _ $ (many nm-empty : (erased Type V) -> (many (NameMap V) m))
  (NMNode _ (None _) $ Nil _))

(def-fns _ $ (many nm-kid : (erased Type V) (subterm many (List $ NMKid V) kids) (many (Char) c) -> (many (KidLookup V c kids) r))
  (let-match many kids (Cons _ k rest) ((Nil _) (KMiss _ _ _ $ NKNil _ c)))
  (let-match many k (MkKid _ c1 lab3 sub3))
  (match many (char-cmp c c1) _
    ((CEq _ _ _) (KHit _ _ _ lab3 sub3 (KHere _ c lab3 sub3 rest) (prove-subterm sub3 kids)))
    ((CLt _ _ _ _ lt)
      (let ((many r)) (tail $ nm-kid _ rest c))
      (let ((erased _) (erased cp)) $ match erased r (((KidLookup V c kids) r2) ((Coercible (Shared) (KidLookup V c rest) r (Shared) (KidLookup V c kids) r2) cp))
        ((KHit _ _ _ lab2 sub2 p st)
          (let ((erased p2)) (KThere _ c lab2 sub2 k rest p))
          (let ((erased st2)) (subterm-trans st (prove-subterm rest kids)))
          (values (KHit _ _ _ lab2 sub2 p2 st2)
            (coercible-ctor (Shared) KHit V V c c rest kids (coercible-refl (Shared) lab2) (coercible-refl (Shared) sub2) p p2 st st2)))
        ((KMiss _ _ _ p) (values (KMiss _ _ _ $ NKLt _ c c1 lab3 sub3 rest lt p) (coercible-ctor (Shared) KMiss V V c c rest kids p $ NKLt _ c c1 lab3 sub3 rest lt p))))
      (coerce r cp))
    ((CGt _ _ _ _ gt)
      (let ((many r)) (tail $ nm-kid _ rest c))
      (let ((erased _) (erased cp)) $ match erased r (((KidLookup V c kids) r2) ((Coercible (Shared) (KidLookup V c rest) r (Shared) (KidLookup V c kids) r2) cp))
        ((KHit _ _ _ lab2 sub2 p st)
          (let ((erased p2)) (KThere _ c lab2 sub2 k rest p))
          (let ((erased st2)) (subterm-trans st (prove-subterm rest kids)))
          (values (KHit _ _ _ lab2 sub2 p2 st2)
            (coercible-ctor (Shared) KHit V V c c rest kids (coercible-refl (Shared) lab2) (coercible-refl (Shared) sub2) p p2 st st2)))
        ((KMiss _ _ _ p) (values (KMiss _ _ _ $ NKGt _ c c1 lab3 sub3 rest gt p) (coercible-ctor (Shared) KMiss V V c c rest kids p $ NKGt _ c c1 lab3 sub3 rest gt p))))
      (coerce r cp))))

(def-fns _ $ (many nm-get : (erased Type V) (many (String) name) (subterm many (NameMap V) m) -> (many (NLookup V name m) r))
  (let-match many m (NMNode _ here kids))
  (let-match many name (SCons c name1)
    ((SNil) (match many here _ ((None _) (NMiss _ _ _ $ NAHere _ kids)) ((Some _ v) (NHit _ _ _ v $ NMHere _ v kids)))))
  (let-match many (nm-kid _ kids c) (KHit _ _ _ lab submap k st) ((KMiss _ _ _ n) (NMiss _ _ _ $ NANoKid _ c name1 here kids n)))
  (let ((many ln) (erased lnp)) (str-length name1))
  (let ((many ll) (erased llp)) (str-length lab))
  (let-match many (lt-dec ln ll) (No _ _ _ _ le-ge)
    ((Yes _ _ _ _ lt) (NMiss _ _ _ $ NADiverge _ c lab name1 here kids submap k $ NPShort lab name1 ln ll lnp llp lt)))
  (let ((erased ge)) (le-lt-succ _ _ le-ge))
  (let ((many p) (many rest) (erased ap) (erased lp)) (str-split name1 ll ln lnp ge))
  (let-match many (str-eq p lab) (Equal _ _ _)
    ((Unequal _ _ _ _ d) (NMiss _ _ _ $ NADiverge _ c lab name1 here kids submap k $ NPDiff lab name1 p rest ll ap lp llp d)))
  (let ((many r)) (tail $ nm-get _ rest (subterm (subterm-trans st (prove-subterm kids m))) submap))
  (let ((erased _) (erased cp)) $ match erased r (((NLookup V name m) r2) ((Coercible (Shared) (NLookup V rest submap) r (Shared) (NLookup V name m) r2) cp))
    ((NHit _ _ _ v q) (values (NHit _ _ _ v $ NMStep _ c lab name1 rest v here kids submap k ap q)
      (coercible-ctor (Shared) NHit V V rest name submap m (coercible-refl (Shared) v) q $ NMStep _ c lab name1 rest v here kids submap k ap q)))
    ((NMiss _ _ _ q) (values (NMiss _ _ _ $ NAStep _ c lab name1 rest here kids submap k ap q)
      (coercible-ctor (Shared) NMiss V V rest name submap m q $ NAStep _ c lab name1 rest here kids submap k ap q))))
  (coerce r cp))

(def-fns _ $ (many nm-put-kid : (erased Type V) (many (List $ NMKid V) acc) (subterm many (List $ NMKid V) kids) (many (Char) c) (many (String) lab) (many (NameMap V) submap) -> (many (List $ NMKid V) r))
  (let-match many kids (Cons _ k rest) ((Nil _) (list-rev-onto _ acc $ Cons _ (MkKid _ c lab submap) $ Nil _)))
  (let-match many k (MkKid _ c1 _ _))
  (match many (char-cmp c c1) _
    ((CEq _ _ _) (list-rev-onto _ acc $ Cons _ (MkKid _ c lab submap) rest))
    (else (tail $ nm-put-kid _ (Cons _ k acc) rest c lab submap))))

(def-fns _ $ (many common-prefix : (erased (String) s) (subterm many (String) a) (many (String) b) (many (Nat) k)
    (erased (String) p) (erased (Append p a s) ap) (erased (StrLength p k) lp) ->
    (many (Nat) n) (many (String) a2) (many (String) b2) (erased (String) q) (erased (Append q a2 s) aq) (erased (StrLength q n) lq))
  (let-match many a (SCons c a1) ((SNil) (values k a b p ap lp)))
  (let-match many b (SCons d b1) ((SNil) (values k a b p ap lp)))
  (let-match many (char-eq c d) (Equal _ _ _) ((Unequal _ _ _ _ _) (values k a b p ap lp)))
  (let ((erased p2) (erased ap2) (erased lp2)) (append-snoc p a1 s c k ap lp))
  (tail $ common-prefix s a1 b1 (Succ k) p2 ap2 lp2))

(def-fns _ $ (many nm-unwind : (erased Type V) (subterm many (List $ NMKid V) frames) (many (NameMap V) m) -> (many (NameMap V) r))
  (let-match many frames (Cons _ f rest) ((Nil _) m))
  (let-match many f (MkKid _ c lab parent))
  (let-match many parent (NMNode _ here kids))
  (tail $ nm-unwind _ rest $ NMNode _ here $ nm-put-kid _ (Nil _) kids c lab m))

(def-fns _ $ (many nm-set-go : (erased Type V) (many (String) name) (many V v) (subterm many (NameMap V) m) (many (List $ NMKid V) frames) -> (many (NameMap V) r))
  (let-match many m (NMNode _ here kids))
  (let-match many name (SCons c name1) ((SNil) (nm-unwind _ frames $ NMNode _ (Some _ v) kids)))
  (let ((many leaf)) (NMNode _ (Some _ v) $ Nil _))
  (let-match many (nm-kid _ kids c) (KHit _ _ _ lab submap _ st) ((KMiss _ _ _ _) (nm-unwind _ frames $ NMNode _ here $ nm-put-kid _ (Nil _) kids c name1 leaf)))
  (let ((many k) (many lt) (many nt) (erased q) (erased aq) (erased lq)) (common-prefix lab lab name1 (Zero) (SNil) (AppNil lab) (SLenNil)))
  (let-match many lt (SCons d lt1)
    ((SNil) (tail $ nm-set-go _ nt v (subterm (subterm-trans st (prove-subterm kids m))) submap $ Cons _ (MkKid _ c lab m) frames)))
  (let ((erased len) (erased ll)) (str-length lab))
  (let ((many lp) (many _) (erased _) (erased _)) (str-split lab k len ll (prefix-lt q lt lab k len aq lq ll)))
  (let ((many mid)) $ match many nt (((NameMap V) _))
    ((SNil) (NMNode _ (Some _ v) $ Cons _ (MkKid _ d lt1 submap) $ Nil _))
    ((SCons e nt1) (NMNode _ (None _) $ Cons _ (MkKid _ d lt1 submap) $ Cons _ (MkKid _ e nt1 leaf) $ Nil _)))
  (nm-unwind _ frames $ NMNode _ here $ nm-put-kid _ (Nil _) kids c lp mid))

(def-fns _ $ (many nm-set : (erased Type V) (many (String) name) (many V v) (subterm many (NameMap V) m) -> (many (NameMap V) r))
  (nm-set-go _ name v m $ Nil _))

; ---- Lists

(def-adts
  ((Concat : (Type A) ((List A) xs) ((List A) ys) ((List A) zs) -> Type)
    enum
    (many CatNil : (erased Type A) (erased (List A) ys) -> (Concat A (Nil A) ys ys))
    (many CatCons : (erased Type A) (erased A x) (erased (List A) rest) (erased (List A) ys) (erased (List A) zs) (erased (Concat A rest ys zs) p)
       -> (Concat A (Cons A x rest) ys (Cons A x zs))))
  ((OutOfRange : (Type A) ((List A) xs) ((Nat) i) -> Type)
    enum
    (many OONil : (erased Type A) (erased (Nat) i) -> (OutOfRange A (Nil A) i))
    (many OOCons : (erased Type A) (erased A y) (erased (List A) rest) (erased (Nat) i) (erased (OutOfRange A rest i) p) -> (OutOfRange A (Cons A y rest) (Succ i))))
  ((NthLookup : (Type A) ((List A) xs) ((Nat) i) -> Type)
    enum
    (many NthHit : (erased Type A) (erased (List A) xs) (erased (Nat) i) (many A x) (erased (Nth A xs i x) p) -> (NthLookup A xs i))
    (many NthMiss : (erased Type A) (erased (List A) xs) (erased (Nat) i) (erased (OutOfRange A xs i) p) -> (NthLookup A xs i))))

(def-fns _ $ (many length-from : (erased Type A) (subterm many (List A) xs) (many (Nat) j) -> (many (Nat) n) (erased (Nat) l) (erased (Length A xs l) p) (erased (Add j l n) s))
  (let-match many xs (Cons _ x rest) ((Nil _) (values j (Zero) (LengthNil _) (add-zero-right j))))
  (let ((many n) (erased l1) (erased p1) (erased s1)) (tail $ length-from _ rest (Succ j)))
  (values n (Succ l1) (LengthCons _ x rest l1 p1) (add-unshift j l1 n s1)))

(def-fns _ $ (many length : (erased Type A) (subterm many (List A) xs) -> (many (Nat) n) (erased (Length A xs n) p))
  (let ((many n) (erased _) (erased p) (erased s)) (length-from _ xs (Zero)))
  (let-match erased s (AddZero _))
  (values n p))

(def-fns _ $ (many replicate-onto : (erased Type A) (subterm many (Nat) n) (many A x) (many (List A) acc) -> (many (List A) r))
  (match many n _
    ((Zero) acc)
    ((Succ k) (tail $ replicate-onto _ k x $ Cons _ x acc))))

(def-fns _ $ (many list-replicate : (erased Type A) (subterm many (Nat) n) (many A x) -> (many (List A) r))
  (replicate-onto _ n x $ Nil _))

(def-fns _ $ (many list-drop : (erased Type A) (subterm many (Nat) n) (many (List A) xs) -> (many (List A) r))
  (let-match many n (Succ k)
    ((Zero) xs))
  (match many xs _ ((Nil _) (Nil _)) ((Cons _ _ rest) (tail $ list-drop _ k rest))))

(def-fns _ $ (many list-length at length : (erased Type A) (many (List A) xs) -> (many (Nat) n))
  (let ((many n) (erased _)) (delegate (length _ xs)))
  n)

; Two lists of one length, entry by entry.
(def-adts
  ((Lockstep : (Type A) (Type B) ((List A) xs) ((List B) ys) -> Type)
    enum
    (many LsNil : (erased Type A) (erased Type B) -> (Lockstep A B (Nil A) (Nil B)))
    (many LsCons : (erased Type A) (erased Type B) (erased A x) (erased B y) (erased (List A) xs) (erased (List B) ys) (erased (Lockstep A B xs ys) p)
       -> (Lockstep A B (Cons A x xs) (Cons B y ys)))))

(def-fns _ $ (erased lockstep-trans : (erased Type A) (erased Type B) (erased Type C) (erased (List A) xs) (erased (List B) ys) (erased (List C) zs)
    (subterm erased (Lockstep A B xs ys) p) (erased (Lockstep B C ys zs) q) -> (erased (Lockstep A C xs zs) r))
  (match erased p _
    ((LsNil _ _)
      (let-match erased q (LsNil _ _))
      (LsNil _ _))
    ((LsCons _ _ x _ xs2 _ p2)
      (let-match erased q (LsCons _ _ _ z _ zs2 q2))
      (LsCons _ _ x z xs2 zs2 $ lockstep-trans _ _ _ _ _ _ p2 q2))))

(def-fns _ $ (erased lockstep-sym : (erased Type A) (erased Type B) (erased (List A) xs) (erased (List B) ys) (subterm erased (Lockstep A B xs ys) p) -> (erased (Lockstep B A ys xs) q))
  (match erased p _
    ((LsNil _ _) (LsNil _ _))
    ((LsCons _ _ x y xs2 ys2 p2) (LsCons _ _ y x ys2 xs2 $ lockstep-sym _ _ _ _ p2))))

(def-adts
  ((LockstepDec : (Type A) (Type B) ((List A) xs) ((List B) ys) -> Type)
    enum
    (many LdYes : (erased Type A) (erased Type B) (erased (List A) xs) (erased (List B) ys) (erased (Lockstep A B xs ys) p) -> (LockstepDec A B xs ys))
    (many LdNo : (erased Type A) (erased Type B) (erased (List A) xs) (erased (List B) ys) -> (LockstepDec A B xs ys))))

(def-fns _ $ (many lockstep-dec : (erased Type A) (erased Type B) (subterm many (List A) xs) (many (List B) ys) -> (many (LockstepDec A B xs ys) r))
  (let-match many xs (Cons _ x xrest)
    ((Nil _) (match many ys _ ((Nil _) (LdYes _ _ _ _ $ LsNil _ _)) ((Cons _ _ _) (LdNo _ _ _ _)))))
  (let-match many ys (Cons _ y yrest) ((Nil _) (LdNo _ _ _ _)))
  (let ((many r)) (tail $ lockstep-dec _ _ xrest yrest))
  (let ((erased _) (erased cp)) $ match erased r (((LockstepDec A B xs ys) r2) ((Coercible (Shared) (LockstepDec A B xrest yrest) r (Shared) (LockstepDec A B xs ys) r2) cp))
    ((LdYes _ _ _ _ p) (values (LdYes _ _ _ _ $ LsCons _ _ x y xrest yrest p) (coercible-ctor (Shared) LdYes A A B B xrest xs yrest ys p $ LsCons _ _ x y xrest yrest p)))
    ((LdNo _ _ _ _) (values (LdNo _ _ _ _) (coercible-ctor (Shared) LdNo A A B B xrest xs yrest ys))))
  (coerce r cp))

(def-fns _ $ (many fit-unload : (erased Type A) (erased Type B) (subterm many (List B) st) (many (List B) acc) (erased (List A) xp ra xs)
    (erased (LRevOnto A xp ra xs) h) (erased (Lockstep A B xp st) lk) (erased (Lockstep A B ra acc) la) -> (many (List B) r) (erased (Lockstep A B xs r) p))
  (let-match many st (Cons _ y st1) ((Nil _) (let-match erased lk (LsNil _ _)) (let-match erased h (LRevNil _ _)) (values acc la)))
  (let-match erased lk (LsCons _ _ x _ xp1 _ lk1))
  (let-match erased h (LRevCons _ _ _ _ _ h1))
  (tail $ fit-unload _ _ st1 (Cons _ y acc) xp1 (Cons _ x ra) xs h1 lk1 (LsCons _ _ x y ra acc la)))

(def-fns _ $ (many list-fit-go : (erased Type A) (erased Type B) (subterm many (List A) xs) (many (List B) ys) (many B filler) (many (List B) st)
    (erased (List A) xp xs0) (erased (LRevOnto A xp xs xs0) h) (erased (Lockstep A B xp st) lk) -> (many (List B) r) (erased (Lockstep A B xs0 r) p))
  (let-match many xs (Cons _ x rest) ((Nil _) (fit-unload _ _ st (Nil _) xp (Nil _) xs0 h lk (LsNil _ _))))
  (let ((many y) (many yrest)) $ match many ys ((B _) ((List B) ys0)) ((Nil _) (values filler $ Nil _)) ((Cons _ y yrest) (values y yrest)))
  (tail $ list-fit-go _ _ rest yrest filler (Cons _ y st) (Cons _ x xp) xs0 (LRevCons _ x xp rest xs0 h) (LsCons _ _ x y xp st lk)))

(def-fns _ $ (many list-fit : (erased Type A) (erased Type B) (subterm many (List A) xs) (many (List B) ys) (many B filler) -> (many (List B) r) (erased (Lockstep A B xs r) p))
  (list-fit-go _ _ xs ys filler (Nil _) (Nil _) xs (LRevNil _ xs) (LsNil _ _)))

(def-fns _ $ (many append-unload : (erased Type A) (subterm many (List A) st) (many (List A) acc) (erased (List A) ra xs ys)
    (erased (LRevOnto A st ra xs) h) (erased (Concat A ra ys acc) c) -> (many (List A) zs) (erased (Concat A xs ys zs) p))
  (let-match many st (Cons _ x st1) ((Nil _) (let-match erased h (LRevNil _ _)) (values acc c)))
  (let-match erased h (LRevCons _ _ _ _ _ h1))
  (tail $ append-unload _ st1 (Cons _ x acc) (Cons _ x ra) xs ys h1 (CatCons _ x ra ys acc c)))

(def-fns _ $ (many list-append : (erased Type A) (subterm many (List A) xs) (many (List A) ys) -> (many (List A) zs) (erased (Concat A xs ys zs) p))
  (let ((many st) (erased h)) (list-reverse _ xs))
  (append-unload _ st ys (Nil _) xs ys h (CatNil _ ys)))

(def-fns _ $ (many list-nth : (erased Type A) (subterm many (List A) xs) (many (Nat) i) -> (many (NthLookup A xs i) r))
  (let-match many xs (Cons _ x rest) ((Nil _) (NthMiss _ _ _ $ OONil _ i)))
  (let-match many i (Succ k) ((Zero) (NthHit _ _ _ x $ NthHere _ x rest)))
  (let ((many r)) (tail $ list-nth _ rest k))
  (let ((erased _) (erased cp)) $ match erased r (((NthLookup A xs i) r2) ((Coercible (Shared) (NthLookup A rest k) r (Shared) (NthLookup A xs i) r2) cp))
    ((NthHit _ _ _ y p) (values (NthHit _ _ _ y $ NthThere _ x rest k y p) (coercible-ctor (Shared) NthHit A A rest xs k i (coercible-refl (Shared) y) p $ NthThere _ x rest k y p)))
    ((NthMiss _ _ _ p) (values (NthMiss _ _ _ $ OOCons _ x rest k p) (coercible-ctor (Shared) NthMiss A A rest xs k i p $ OOCons _ x rest k p))))
  (coerce r cp))

(def-fns _ $ (many list-nth-or : (erased Type A) (many (List A) xs) (many (Nat) i) (many A dflt) -> (many A r))
  (match many (list-nth _ xs i) _ ((NthHit _ _ _ x _) x) ((NthMiss _ _ _ _) dflt)))

(def-fns _ $ (many list-pop : (erased Type A) (many (List A) xs) (many A dflt) -> (many A x) (many (List A) rest))
  (match many xs _ ((Cons _ x rest) (values x rest)) ((Nil _) (values dflt $ Nil _))))

(def-fns _ $ (many list1 : (erased Type A) (many A x) -> (many (List A) r))
  (Cons _ x $ Nil _))

(def-fns _ $ (many list-is-empty : (erased Type A) (many (List A) xs) -> (many (Bool) r))
  (match many xs _ ((Nil _) (BTrue)) ((Cons _ _ _) (BFalse))))

(def-fns _ $ (many is-some : (erased Type A) (many (Maybe A) m) -> (many (Bool) r))
  (match many m _ ((Some _ _) (BTrue)) ((None _) (BFalse))))

(def-fns _ $ (many maybe-or : (erased Type A) (many (Maybe A) m) (many A d) -> (many A r))
  (match many m _ ((Some _ x) x) ((None _) d)))

(def-fns _ $ (many list-mem-str : (subterm many (List $ String) xs) (many (String) x) -> (many (Bool) r))
  (let-match many xs (Cons _ y rest)
    ((Nil _) (BFalse)))
  (match many (str-eqb x y) _ ((BTrue) (BTrue)) ((BFalse) (tail $ list-mem-str rest x))))

(def-fns _ $ (many index-of-bin : (subterm many (List $ Nat) xs) (many (Nat) x) (many (Nat) i) -> (many (Maybe $ Nat) r))
  (let-match many xs (Cons _ y rest) ((Nil _) (None _)))
  (match many (nat-eqb x y) _
    ((BTrue) (Some _ i))
    ((BFalse) (tail $ index-of-bin rest x $ Succ i))))

(def-fns _ $ (many list-mem-bin : (subterm many (List $ Nat) xs) (many (Nat) x) -> (many (Bool) r))
  (let-match many xs (Cons _ y rest) ((Nil _) (BFalse)))
  (match many (nat-eqb x y) _ ((BTrue) (BTrue)) ((BFalse) (tail $ list-mem-bin rest x))))

(def-fns _ $ (many join-strs-onto : (many (Rope) acc) (subterm many (List $ String) xs) (many (String) sep) -> (many (String) r))
  (let-match many xs (Cons _ x rest) ((Nil _) (rope-str acc)))
  (tail $ join-strs-onto (RCat acc $ RCat (RStr sep) $ RStr x) rest sep))

(def-fns _ $ (many join-strs : (subterm many (List $ String) xs) (many (String) sep) -> (many (String) r))
  (let-match many xs (Cons _ x rest) ((Nil _) ""))
  (join-strs-onto (RStr x) rest sep))

(let ((many framed-pairs)) $ Cons _ (MkPair _ _ #\x01 #\A) $ Cons _ (MkPair _ _ #\x02 #\B) $ Cons _ (MkPair _ _ #\x03 #\C) $ Cons _ (MkPair _ _ #\x04 #\D) $ Nil _)

(def-fns _ $ (many framed-swap : (many (Bool) back) (subterm many (List $ Pair (Char) (Char)) ps) (many (Char) c) -> (many (Maybe $ Char) r))
  (let-match many ps (Cons _ p rest) ((Nil _) (None _)))
  (let-match many p (MkPair _ _ raw code))
  (match many (char-eqb c $ match many back (((Char) _)) ((BTrue) code) ((BFalse) raw)) _
    ((BTrue) (Some _ $ match many back (((Char) _)) ((BTrue) raw) ((BFalse) code)))
    ((BFalse) (tail $ framed-swap back rest c))))

(def-fns _ $ (many framed-quote-onto : (many (Rope) acc) (subterm many (String) s) -> (many (Rope) r))
  (let-match many s (SCons c rest) ((SNil) acc))
  (tail $ framed-quote-onto (match many (framed-swap (BFalse) framed-pairs c) (((Rope) _)) ((Some _ e) (RCat acc $ RCat (RChar #\x04) $ RChar e)) ((None _) (RCat acc $ RChar c))) rest))

(def-fns _ $ (many framed-quote : (many (String) s) -> (many (String) r))
  (rope-str $ framed-quote-onto (REmpty) s))

(def-fns _ $ (many framed-unquote-onto : (many (Rope) acc) (subterm many (String) s) -> (many (Rope) r))
  (let-match many s (SCons c rest) ((SNil) acc))
  (let-match many (char-eqb c #\x04) (BTrue) ((BFalse) (tail $ framed-unquote-onto (RCat acc $ RChar c) rest)))
  (let-match many rest (SCons e more) ((SNil) acc))
  (tail $ framed-unquote-onto (RCat acc $ RChar $ maybe-or _ (framed-swap (BTrue) framed-pairs e) e) more))

(def-fns _ $ (many framed-unquote : (many (String) s) -> (many (String) r))
  (rope-str $ framed-unquote-onto (REmpty) s))

(def-fns _ $ (many nat-min : (many (Nat) a) (many (Nat) b) -> (many (Nat) c))
  (match many (nat-lt a b) _ ((BTrue) a) ((BFalse) b)))

(let ((erased thirty-two-u62)) (u8-u62 _ (prove-literal-lt 32 u8-modulus)))

(def-fns _ $ (many case-pair : (many (Char) upper) (many (Char) lower) -> (many (Bool) r))
  (let-match many (char-between upper #\A #\Z) (BTrue) ((BFalse) (BFalse)))
  (let ((many d) (erased pd)) (char-minus lower upper))
  (is-same _ _ _ _ $ u62-eq d 32 pd thirty-two-u62))

(def-fns _ $ (many char-eq-nocase : (many (Char) a) (many (Char) b) -> (many (Bool) r))
  (or (char-eqb a b) $ or (case-pair a b) $ case-pair b a))

(def-fns _ $ (many distance-first-row : (subterm many (String) bs) (many (Nat) j) (many (List $ Nat) acc) -> (many (List $ Nat) r))
  (let-match many bs (SCons _ rest) ((SNil) (list-rev _ $ Cons _ j acc)))
  (tail $ distance-first-row rest (Succ j) $ Cons _ j acc))

(def-fns _ $ (many distance-swap : (many (Char) c) (many (Maybe $ Char) cp) (many (Char) bc) (many (Maybe $ Char) bp) (many (List $ Nat) up2) -> (many (Maybe $ Nat) r))
  (let-match many cp (Some _ ap) ((None _) (None _)))
  (let-match many bp (Some _ bq) ((None _) (None _)))
  (let-match many up2 (Cons _ q _) ((Nil _) (None _)))
  (match many (and (char-eq-nocase c bq) $ char-eq-nocase ap bc) _ ((BTrue) (Some _ q)) ((BFalse) (None _))))

(def-fns _ $ (many distance-row : (many (Char) c) (many (Maybe $ Char) cp) (subterm many (String) bs) (many (Maybe $ Char) bp)
    (many (List $ Nat) up) (many (List $ Nat) up2) (many (Nat) left) (many (List $ Nat) acc) -> (many (List $ Nat) r))
  (let-match many bs (SCons bc rest) ((SNil) (list-rev _ acc)))
  (let-match many up (Cons _ diag up-rest) ((Nil _) (list-rev _ acc)))
  (let-match many up-rest (Cons _ above _) ((Nil _) (list-rev _ acc)))
  (let ((many best)) (nat-min (Succ $ nat-min above left) $ match many (char-eq-nocase c bc) (((Nat) _)) ((BTrue) diag) ((BFalse) (Succ diag))))
  (let ((many here)) (match many (distance-swap c cp bc bp up2) (((Nat) _)) ((Some _ q) (nat-min best $ Succ q)) ((None _) best)))
  (let ((many up2-next)) (match many bp (((List $ Nat) _)) ((None _) up2) ((Some _ _) (match many up2 (((List $ Nat) _)) ((Nil _) up2) ((Cons _ _ r2) r2)))))
  (tail $ distance-row c cp rest (Some _ bc) up-rest up2-next here $ Cons _ here acc))

(def-fns _ $ (many distance-rows : (subterm many (String) xs) (many (Maybe $ Char) cp) (many (String) b) (many (Nat) i) (many (List $ Nat) up) (many (List $ Nat) up2) -> (many (List $ Nat) r))
  (let-match many xs (SCons c rest) ((SNil) up))
  (let ((many row)) (distance-row c cp b (None _) up up2 (Succ i) $ Cons _ (Succ i) $ Nil _))
  (tail $ distance-rows rest (Some _ c) b (Succ i) row up))

(def-fns _ $ (many distance : (many (String) a) (many (String) b) -> (many (Nat) d))
  (let ((many first)) (distance-first-row b 0 $ Nil _))
  (let-match many (list-rev _ $ distance-rows a (None _) b 0 first first) (Cons _ d _) ((Nil _) 0))
  d)

; ---- Rope: output built as a tree of chunks (the prelude's), flattened once

(def-fns _ $ (many rcat : (many (Rope) a) (many (Rope) b) -> (many (Rope) r))
  (RCat a b))

(def-fns _ $ (many rcat3 : (many (Rope) a) (many (Rope) b) (many (Rope) c) -> (many (Rope) r))
  (RCat a $ RCat b c))

(def-fns _ $ (many rcat4 : (many (Rope) a) (many (Rope) b) (many (Rope) c) (many (Rope) d) -> (many (Rope) r))
  (RCat a $ RCat b $ RCat c d))

(def-fns _ $ (many rcat5 : (many (Rope) a) (many (Rope) b) (many (Rope) c) (many (Rope) d) (many (Rope) e) -> (many (Rope) r))
  (RCat a $ RCat b $ RCat c $ RCat d e))

(def-fns _ $ (many rwrap : (many (String) open) (many (Rope) body) (many (String) close) -> (many (Rope) r))
  (rcat3 (RStr open) body $ RStr close))

(def-fns _ $ (many rjoin-onto : (many (Rope) acc) (subterm many (List $ Rope) rs) (many (Rope) sep) -> (many (Rope) r))
  (let-match many rs (Cons _ r rest) ((Nil _) acc))
  (tail $ rjoin-onto (RCat acc $ RCat sep r) rest sep))

; Ropes joined by a separator.
(def-fns _ $ (many rjoin : (subterm many (List $ Rope) rs) (many (String) sep) -> (many (Rope) r))
  (let-match many rs (Cons _ r rest) ((Nil _) (REmpty)))
  (rjoin-onto r rest $ RStr sep))

(let ((erased sixteen-u62)) (u8-u62 _ (prove-literal-lt 16 u8-modulus)))
(let ((many hex-digits)) "0123456789abcdef")
(let ((many hex-digits-len) (erased hex-digits-sl)) (str-length hex-digits))
(comptime-match many (nat-eq hex-digits-len 16) (Equal _ _ _))

(def-fns _ $ (many hex-chars : (many (Nat) k) (erased (Lt k u8-modulus) q) -> (many (Char) hi) (many (Char) lo))
  (let ((many h) (many l) (erased kk) (erased mm) (erased ad) (erased lt-l) (erased _) (erased _))
    (u62-divmod k 16 (u8-u62 _ q) sixteen-u62 sixteen-positive))
  (let ((many hc) (erased _) (erased _) (erased _) (erased _)) (str-get hex-digits h 16 hex-digits-sl (div-small h 16 16 kk l k u8-modulus mm ad q sixteen-squared)))
  (let ((many lc) (erased _) (erased _) (erased _) (erased _)) (str-get hex-digits l 16 hex-digits-sl lt-l))
  (values hc lc))

(def-fns _ $ (many hex-byte-rope : (many (Char) c) -> (many (Rope) r))
  (let-match many c (MkChar u))
  (let-match many u (MkU8 k q))
  (let ((many hi) (many lo)) (hex-chars k q))
  (rcat (RChar hi) $ RChar lo))

(def-fns _ $ (many word-char : (many (Char) c) -> (many (Bool) r))
  (and (char-between c #\! #\~) $ not $ or (char-eqb c #\x28) $ or (char-eqb c #\x29) $ char-eqb c #\x3b))

; Bare where the reader's word syntax admits the character, hexadecimal otherwise.
(def-fns _ $ (many lit-char-rope : (many (Char) c) -> (many (Rope) r))
  (let-match many (char-eqb c #\space) (BFalse) ((BTrue) (RStr "#\\space")))
  (let-match many (char-eqb c #\newline) (BFalse) ((BTrue) (RStr "#\\newline")))
  (let-match many (char-eqb c #\tab) (BFalse) ((BTrue) (RStr "#\\tab")))
  (let-match many (word-char c) (BFalse) ((BTrue) (rcat (RStr "#\\") $ RChar c)))
  (rcat (RStr "#\\x") $ hex-byte-rope c))

(def-fns _ $ (many all-word-chars : (subterm many (String) s) -> (many (Bool) r))
  (match many s _
    ((SNil) (BTrue))
    ((SCons c rest) (and (word-char c) $ tail $ all-word-chars rest))))

(def-fns _ $ (many is-plain-name : (many (String) s) -> (many (Bool) r))
  (let-match many s (SCons c _) ((SNil) (BFalse)))
  (and (all-word-chars s) $ and (not $ is-literal-name s) $ and (not $ str-eqb s "_") $ and (not $ str-eqb s "$")
    $ and (not $ char-eqb c #\") $ and (not $ is-reserved-name s) $ not $ str-starts "#\"" s))

(def-adts $ (Multiplicity : -> Type)
  enum
  (many Erased : -> (Multiplicity))
  (many Many : -> (Multiplicity))
  (many Once : -> (Multiplicity)))

(def-adts $ (Reading : -> Type)
  enum
  (many MintedIs : -> (Reading))
  (many MintedType : -> (Reading)))

(def-fns _ $ (many reading-eq : (many (Reading) a) (many (Reading) b) -> (many (Bool) r))
  (match many a _
    ((MintedIs) (match many b _ ((MintedIs) (BTrue)) ((MintedType) (BFalse))))
    ((MintedType) (match many b _ ((MintedIs) (BFalse)) ((MintedType) (BTrue))))))

(def-adts $ (Shown : -> Type)
  enum
  (many ShText : (many (String) s) -> (Shown))
  (many ShNat : (many (Nat) n) -> (Shown))
  (many ShChr : (many (Char) c) -> (Shown))
  (many ShStr : (many (String) s) -> (Shown)))

(def-adts $ (Name : -> Type)
  enum
  (many NSrc : (many (String) s) -> (Name))
  (many NGen : (many (Nat) n) (many (String) s) -> (Name))
  (many NHandle : (many (Nat) id) (many (Reading) rd) (many (Multiplicity) m) (many (Shown) shown) -> (Name)))

(def-fns _ $ (many name-eq : (many (Name) a) (many (Name) b) -> (many (Bool) r))
  (match many a _
    ((NSrc s) (match many b _ ((NSrc t) (str-eqb s t)) (else (BFalse))))
    ((NGen m _) (match many b _ ((NGen n _) (nat-eqb m n)) (else (BFalse))))
    ((NHandle m ra _ _) (match many b _ ((NHandle n rb _ _) (and (nat-eqb m n) $ reading-eq ra rb)) (else (BFalse))))))

(def-adts $ (NameIndex : (Type V) -> Type)
  enum
  (many MkNameIndex : (erased Type V) (many (NameMap V) src) (many (List $ Pair (Name) V) gen) -> (NameIndex V)))

(def-fns _ $ (many name-index-empty : (erased Type V) -> (many (NameIndex V) m))
  (MkNameIndex _ (nm-empty _) (Nil _)))

(def-fns _ $ (many gen-get : (erased Type V) (many (Name) n) (subterm many (List $ Pair (Name) V) gs) -> (many (Maybe V) r))
  (let-match many gs (Cons _ g rest) ((Nil _) (None _)))
  (let-match many g (MkPair _ _ k v))
  (match many (name-eq k n) _ ((BTrue) (Some _ v)) ((BFalse) (tail $ gen-get _ n rest))))

(def-fns _ $ (many gen-id : (many (Name) n) -> (many (Nat) k))
  (match many n _ ((NGen k _) k) (else 0)))

(def-fns _ $ (many gen-set : (erased Type V) (many (Name) n) (many V v) (many (List $ Pair (Name) V) acc) (subterm many (List $ Pair (Name) V) gs) -> (many (List $ Pair (Name) V) r))
  (let-match many gs (Cons _ g rest) ((Nil _) (list-rev-onto _ acc $ Cons _ (MkPair _ _ n v) $ Nil _)))
  (let-match many g (MkPair _ _ k _))
  (match many (nat-lt (gen-id k) $ gen-id n) _
    ((BTrue) (tail $ gen-set _ n v (Cons _ g acc) rest))
    ((BFalse) (list-rev-onto _ acc $ Cons _ (MkPair _ _ n v) $ match many (name-eq k n) (((List $ Pair (Name) V) _)) ((BTrue) rest) ((BFalse) gs)))))

(def-fns _ $ (many name-index-get : (erased Type V) (many (Name) n) (many (NameIndex V) m) -> (many (Maybe V) r))
  (let-match many m (MkNameIndex _ src gen))
  (let-match many n (NSrc s) (else (gen-get _ n gen)))
  (match many (nm-get _ s src) _ ((NHit _ _ _ x _) (Some _ x)) ((NMiss _ _ _ _) (None _))))

(def-fns _ $ (many name-index-set : (erased Type V) (many (Name) n) (many V v) (many (NameIndex V) m) -> (many (NameIndex V) r))
  (let-match many m (MkNameIndex _ src gen))
  (match many n _
    ((NSrc s) (MkNameIndex _ (nm-set _ s v src) gen))
    (else (MkNameIndex _ src $ gen-set _ n v (Nil _) gen))))

(def-adts $ (KidsWeight : (Type V) ((List $ NMKid V) kids) ((Nat) n) -> Type)
  enum
  (many KwNil : (erased Type V) -> (KidsWeight V (Nil $ NMKid V) (Zero)))
  (many KwCons : (erased Type V) (erased (Char) c) (erased (String) lab) (erased (Maybe V) here) (erased (List $ NMKid V) kids rest) (erased (Nat) a b n)
     (erased (KidsWeight V kids a) p) (erased (KidsWeight V rest b) q) (erased (Add (Succ a) (Succ b) n) s)
     -> (KidsWeight V (Cons (NMKid V) (MkKid V c lab $ NMNode V here kids) rest) n)))

(def-fns _ $ (erased kids-weight : (erased Type V) (subterm erased (List $ NMKid V) kids) -> (erased (Nat) n) (erased (KidsWeight V kids n) p))
  (let-match erased kids (Cons _ k rest) ((Nil _) (values (Zero) (KwNil _))))
  (let-match erased k (MkKid _ c lab submap))
  (let-match erased submap (NMNode _ here kids2))
  (let ((erased a) (erased p)) (kids-weight _ kids2))
  (let ((erased b) (erased q)) (kids-weight _ rest))
  (let ((erased n) (erased s)) (add (Succ a) (Succ b)))
  (values n (KwCons _ c lab here kids2 rest a b n p q s)))

(def-adts $ (EntryFrames : (Type V) ((Nat) n) -> Type)
  enum
  (many EfTop : (erased Type V) -> (EntryFrames V (Zero)))
  (many EfPush : (erased Type V) (many (List $ NMKid V) kids) (many (Rope) path) (erased (Nat) a b n) (erased (KidsWeight V kids a) p)
     (many (EntryFrames V b) up) (erased (Add (Succ a) b n) s) -> (EntryFrames V n)))

(def-fns _ $ (many here-entry : (erased Type V) (many (Maybe V) here) (many (Rope) path) (many (List $ Pair (Name) V) acc) -> (many (List $ Pair (Name) V) r))
  (match many here _ ((None _) acc) ((Some _ v) (Cons _ (MkPair _ _ (NSrc $ rope-str path) v) acc))))

; Every name a NameMap holds, with its value.
(def-fns _ $ (many nm-entries-go : (erased Type V) (subterm erased (Nat) fuel) (many (List $ NMKid V) kids) (many (Rope) path) (erased (Nat) a b)
    (erased (KidsWeight V kids a) p) (many (EntryFrames V b) frames) (erased (Add a b fuel) s) (many (List $ Pair (Name) V) acc) -> (many (List $ Pair (Name) V) r))
  (let-match many kids (Cons _ k rest)
    ((Nil _)
      (let-match erased p (KwNil _))
      (let-match many frames (EfPush _ kids2 path2 a2 b2 _ p2 up s2) ((EfTop _) acc))
      (let ((erased f) (erased t) (erased lt)) (walk-resume b fuel a2 b2 s s2))
      (tail $ nm-entries-go _ (subterm (lt-subterm f fuel lt)) f kids2 path2 a2 b2 p2 up t acc)))
  (let-match many k (MkKid _ c lab submap))
  (let-match many submap (NMNode _ here kids2))
  (let-match erased p (KwCons _ _ _ _ _ _ ka kb _ pk pr sk))
  (let ((erased nb) (erased f) (erased t) (erased u) (erased lt)) (walk-enter ka kb a b fuel sk s))
  (let ((many path2)) (rcat3 path (RChar c) (RStr lab)))
  (tail $ nm-entries-go _ (subterm (lt-subterm f fuel lt)) f kids2 path2 ka nb pk (EfPush _ rest path kb b nb pr frames t) u $ here-entry _ here path2 acc))

(def-fns _ $ (many name-index-entries : (erased Type V) (many (NameIndex V) m) -> (many (List $ Pair (Name) V) r))
  (let-match many m (MkNameIndex _ src gen))
  (let-match many src (NMNode _ here kids))
  (let ((erased n) (erased p)) (kids-weight _ kids))
  (nm-entries-go _ n kids (REmpty) n (Zero) p (EfTop _) (add-zero-right n) $ here-entry _ here (REmpty) $ list-rev _ gen))

; ---- lemmas over the prelude's Lt and Double, shared with heap.sl and core.sl's fact table

(def-fns _ $ (erased absurd lt-zero : (erased (Nat) a) (erased (Lt a (Zero)) p) -> (erased (False) f))
  p)

(def-fns _ $ (erased le-trans : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (erased (Lt a (Succ b)) p) (erased (Lt b (Succ c)) q) -> (erased (Lt a (Succ c)) r))
  (lt-le-trans a (Succ b) (Succ c) p (LtS b (Succ c) q)))

(def-fns _ $ (erased double-lt-inv : (erased (Nat) m) (erased (Nat) d) (erased (Nat) l) (erased (Nat) s) (subterm erased (Double m d) p) (erased (Double l s) q) (erased (Lt d s) lt) -> (erased (Lt m l) r))
  (match erased p _
    ((D0)
      (match erased q _
        (absurd (D0) (lt-zero d lt))
        ((DS l1 _ _) (LtZ l1))))
    ((DS m1 d1 p1)
      (let-match erased q (DS l1 s1 q1) (absurd (D0) (lt-zero d lt)))
      (let-match erased lt (LtS _ _ lt1))
      (let-match erased lt1 (LtS _ _ lt2))
      (LtS m1 l1 (double-lt-inv m1 d1 l1 s1 p1 q1 lt2)))))


; ---- a trie's size against a bound on its keys, the measure a walk over one recurses on

(def-fns _ $ (erased lt-drop : (erased (Nat) d) (erased (Nat) s) (erased (Lt (Succ d) s) p) -> (erased (Lt d s) q))
  (let-match erased p (LtS _ y q))
  (lt-weaken d y q))

(def-fns _ $ (erased double-le-inv : (erased (Nat) m) (erased (Nat) d) (erased (Nat) r) (erased (Nat) s) (erased (Double m d) p) (erased (Double r s) q) (erased (Lt d (Succ s)) lt) -> (erased (Lt m (Succ r)) res))
  (double-lt-inv m d (Succ r) (Succ (Succ s)) p (DS r s q) (lt-weaken d (Succ s) lt)))

(def-adts $ (Braun : ((Nat) l) ((Nat) r) -> Type)
  enum
  (many BrEq : (erased (Nat) n) -> (Braun n n))
  (many BrOne : (erased (Nat) n) -> (Braun (Succ n) n)))

(def-fns _ $ (erased half-lt-one : (erased (Nat) m) (erased (Nat) d) (erased (Nat) l) (erased (Nat) r) (erased (Nat) s) (erased (Double m d) dd) (erased (Add l r s) sum) (erased (Braun l r) bal) (erased (Lt d s) lt) -> (erased (Lt m l) res))
  (let-match erased bal (BrOne n) ((BrEq n) (double-lt-inv m d n s dd (add-diag-double n s sum) lt)))
  (let-match erased sum (AddSucc _ _ c1 q))
  (double-le-inv m d n c1 dd (add-diag-double n c1 q) lt))

(def-fns _ $ (erased half-lt-two : (erased (Nat) m) (erased (Nat) d) (erased (Nat) l) (erased (Nat) r) (erased (Nat) s) (erased (Double m d) dd) (erased (Add l r s) sum) (erased (Braun l r) bal) (erased (Lt (Succ d) s) lt) -> (erased (Lt m r) res))
  (let-match erased bal (BrOne n) ((BrEq n) (double-lt-inv m d n s dd (add-diag-double n s sum) (lt-drop d s lt))))
  (let-match erased sum (AddSucc _ _ c1 q))
  (let-match erased lt (LtS _ _ lt1))
  (double-lt-inv m d n c1 dd (add-diag-double n c1 q) lt1))

; [size] how many entries a trie holds, [max] a bound every key in it is below. The node case splits
; max the way the trie splits keys: key 0 sits here, 2m+1 in one, 2m+2 in two, so a node bounded by
; Succ m1 has children bounded by l and r with l + r = m1 and l either r or r + 1.
(def-adts $ (Bounded : (Type V) ((IdMap V) m) ((Nat) size) ((Nat) max) -> Type)
  enum
  (many BdEmpty : (erased Type V) (erased (Nat) max) -> (Bounded V (MEmpty V) (Zero) max))
  (many BdNone : (erased Type V) (erased (IdMap V) one) (erased (IdMap V) two)
     (erased (Nat) l) (erased (Nat) r) (erased (Nat) m1) (erased (Add l r m1) sum) (erased (Braun l r) bal)
     (erased (Nat) so) (erased (Bounded V one so l) bo) (erased (Nat) st) (erased (Bounded V two st r) bt)
     (erased (Nat) sot) (erased (Add so st sot) ssum) -> (Bounded V (MNode V (None V) one two) sot (Succ m1)))
  (many BdSome : (erased Type V) (erased V v) (erased (IdMap V) one) (erased (IdMap V) two)
     (erased (Nat) l) (erased (Nat) r) (erased (Nat) m1) (erased (Add l r m1) sum) (erased (Braun l r) bal)
     (erased (Nat) so) (erased (Bounded V one so l) bo) (erased (Nat) st) (erased (Bounded V two st r) bt)
     (erased (Nat) sot) (erased (Add so st sot) ssum) -> (Bounded V (MNode V (Some V v) one two) (Succ sot) (Succ m1))))

(def-fns _ $ (erased add-le-right : (erased (Nat) x) (erased (Nat) y) (erased (Nat) z)
    (subterm erased (Add x y z) p) -> (erased (Lt y (Succ z)) r))
  (match erased p _
    ((AddZero _) (lt-succ y))
    ((AddSucc a b c q) (lt-weaken y (Succ c) (add-le-right a b c q)))))

; sums are monotone: a <= x and b <= y give a + b <= x + y
(def-fns _ $ (erased add-mono : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (subterm erased (Add a b c) p)
    (erased (Nat) x) (erased (Nat) y) (erased (Nat) z) (erased (Add x y z) q)
    (erased (Lt a (Succ x)) la) (erased (Lt b (Succ y)) lb) -> (erased (Lt c (Succ z)) r))
  (let-match erased p (AddSucc a0 b0 c0 p0) ((AddZero _) (le-trans b y z lb (add-le-right x y z q))))
  (match erased q _
    (absurd (AddZero _)
      (let-match erased la (LtS _ _ la0)) (lt-zero a0 la0))
    ((AddSucc x0 y0 z0 q0)
      (let-match erased la (LtS _ _ la0))
      (LtS c0 (Succ z0) (add-mono a0 b0 c0 p0 x0 y0 z0 q0 la0 lb)))))

; the point: a trie bounded by max holds at most max entries
(def-fns _ $ (erased bounded-le : (erased Type V) (erased (IdMap V) m) (erased (Nat) size) (erased (Nat) max)
    (subterm erased (Bounded V m size max) b) -> (erased (Lt size (Succ max)) r))
  (match erased b _
    ((BdEmpty _ mx) (LtZ mx))
    ((BdNone _ one two l r m1 sum _ so bo st bt sot ssum)
      (lt-weaken sot (Succ m1) (add-mono so st sot ssum l r m1 sum (bounded-le _ one so l bo) (bounded-le _ two st r bt))))
    ((BdSome _ _ one two l r m1 sum _ so bo st bt sot ssum)
      (LtS sot (Succ m1) (add-mono so st sot ssum l r m1 sum (bounded-le _ one so l bo) (bounded-le _ two st r bt))))))

; ---- reading an Absent witness at the child the key's halving leads to

(def-fns _ $ (erased absurd absent-not-some : (erased Type V) (erased V v) (erased (IdMap V) one) (erased (IdMap V) two)
    (erased (Absent V (Zero) (MNode V (Some V v) one two)) ab) -> (erased (False) f))
  ab)

(def-fns _ $ (erased absent-one : (erased Type V) (erased (Nat) k1) (erased (Nat) d) (erased (Double k1 d) dd)
    (erased (Maybe V) here) (erased (IdMap V) one) (erased (IdMap V) two)
    (erased (Absent V (Succ d) (MNode V here one two)) ab) -> (erased (Absent V k1 one) r))
  (let-match erased ab (AB1 _ k2 _ dd2 _ _ _ sub2)
    (absurd (AB2 _ k2 d2 dd2 _ _ _ _) (double-parity k1 k2 d2 dd dd2)))
  (match erased (double-inj k1 k2 d dd dd2) _ ((Refl _ _) sub2)))

(def-fns _ $ (erased absent-two : (erased Type V) (erased (Nat) k1) (erased (Nat) d) (erased (Double k1 d) dd)
    (erased (Maybe V) here) (erased (IdMap V) one) (erased (IdMap V) two)
    (erased (Absent V (Succ (Succ d)) (MNode V here one two)) ab) -> (erased (Absent V k1 two) r))
  (let-match erased ab (AB2 _ k2 _ dd2 _ _ _ sub2)
    (absurd (AB1 _ k2 _ dd2 _ _ _ _) (double-parity k2 k1 d dd2 dd)))
  (match erased (double-inj k1 k2 d dd dd2) _ ((Refl _ _) sub2)))

; ---- splitting a bound the way the trie splits keys
(def-fns _ $ (erased split-bound : (subterm erased (Nat) m1) ->
    (erased (Nat) l) (erased (Nat) r) (erased (Add l r m1) sum) (erased (Braun l r) bal))
  (let-match erased m1 (Succ m0) ((Zero) (values (Zero) (Zero) (AddZero (Zero)) (BrEq (Zero)))))
  (let ((erased l0) (erased r0) (erased sum0) (erased bal0)) (split-bound m0))
  (values (Succ r0) l0 (AddSucc r0 l0 m0 (add-comm l0 r0 m0 sum0))
    (match erased bal0 (((Braun (Succ r0) l0) _))
      ((BrEq n) (BrOne n))
      ((BrOne n) (BrEq (Succ n))))))

(def-fns _ $ (erased lt-succ-inv : (erased (Nat) a) (erased (Nat) b) (erased (Lt (Succ a) (Succ b)) p) ->
    (erased (Lt a b) q))
  (let-match erased p (LtS _ _ q))
  q)

; a bound a key sits under is a successor, and splits the way the trie does
(def-fns _ $ (erased bound-split : (erased (Nat) max) (erased (Nat) k) (erased (Lt k max) lk) ->
    (erased (Nat) m1) (erased (Eq (Nat) max (Succ m1)) e)
    (erased (Nat) l) (erased (Nat) r) (erased (Add l r m1) sum) (erased (Braun l r) bal))
  (match erased lk _
    ((LtZ b)
      (let ((erased l) (erased r) (erased s) (erased ba)) (split-bound b))
      (values b (Refl (Nat) (Succ b)) l r s ba))
    ((LtS _ y _)
      (let ((erased l) (erased r) (erased s) (erased ba)) (split-bound y))
      (values y (Refl (Nat) (Succ y)) l r s ba))))

(def-fns _ $ (erased view-bounded : (erased Type V) (erased (IdMap V) m) (erased (Maybe V) here) (erased (IdMap V) one two) (erased (Nat) size max k)
    (erased (NodeView V m here one two) nv) (erased (Bounded V m size max) bd) (erased (Lt k max) lk) -> (erased (Bounded V (MNode V here one two) size max) b2))
  (let-match erased nv (NvEmpty _) ((NvNode _ _ _ _) bd))
  (let-match erased bd (BdEmpty _ _))
  (let ((erased m1) (erased eqm) (erased l) (erased r) (erased sum) (erased bal)) (bound-split max k lk))
  (let-match erased eqm (Refl _ _))
  (BdNone _ _ _ l r m1 sum bal (Zero) (BdEmpty _ l) (Zero) (BdEmpty _ r) (Zero) (AddZero (Zero))))

; inserting a key the trie lacks, below its bound: the size goes up by exactly one
(def-fns _ $ (erased set-bounded : (erased Type V) (erased (Nat) k) (erased V v) (erased (IdMap V) m m2) (subterm erased (SetAt V k v m m2) sa)
    (erased (Nat) size max) (erased (Bounded V m size max) bd) (erased (Absent V k m) ab) (erased (Lt k max) lk) ->
    (erased (Bounded V m2 (Succ size) max) bd2))
  (match erased sa _
    ((SaHere _ _ _ one two here nv)
      (let ((erased abn)) $ match erased nv (((Absent V k (MNode V here one two)) _)) ((NvEmpty _) (ABHere _ one two)) ((NvNode _ _ _ _) ab))
      (match erased (view-bounded _ m here one two size max k nv bd lk) _
        ((BdNone _ _ _ l r m1 sum bal so bo st bt sot ssum) (BdSome _ v _ _ l r m1 sum bal so bo st bt sot ssum))
        (absurd (BdSome _ v0 _ _ _ _ _ _ _ _ _ _ _ _ _) (absent-not-some _ v0 one two abn))))
    ((SaOne _ k1 d dd _ _ one two one2 here nv p)
      (let ((erased abo)) $ match erased nv (((Absent V k1 one) _)) ((NvEmpty _) (ABEmpty _ k1)) ((NvNode _ _ _ _) (absent-one _ k1 d dd here one two ab)))
      (match erased (view-bounded _ m here one two size max k nv bd lk) _
        ((BdNone _ _ _ l r m1 sum bal so bo st bt sot ssum)
          (BdNone _ _ _ l r m1 sum bal (Succ so) (set-bounded _ k1 v one one2 p so l bo abo (half-lt-one k1 d l r m1 dd sum bal (lt-succ-inv d m1 lk)))
            st bt (Succ sot) (AddSucc so st sot ssum)))
        ((BdSome _ v0 _ _ l r m1 sum bal so bo st bt sot ssum)
          (BdSome _ v0 _ _ l r m1 sum bal (Succ so) (set-bounded _ k1 v one one2 p so l bo abo (half-lt-one k1 d l r m1 dd sum bal (lt-succ-inv d m1 lk)))
            st bt (Succ sot) (AddSucc so st sot ssum)))))
    ((SaTwo _ k1 d dd _ _ one two two2 here nv p)
      (let ((erased abt)) $ match erased nv (((Absent V k1 two) _)) ((NvEmpty _) (ABEmpty _ k1)) ((NvNode _ _ _ _) (absent-two _ k1 d dd here one two ab)))
      (match erased (view-bounded _ m here one two size max k nv bd lk) _
        ((BdNone _ _ _ l r m1 sum bal so bo st bt sot ssum)
          (BdNone _ _ _ l r m1 sum bal so bo (Succ st) (set-bounded _ k1 v two two2 p st r bt abt (half-lt-two k1 d l r m1 dd sum bal (lt-succ-inv (Succ d) m1 lk)))
            (Succ sot) (add-succ-right so st sot ssum)))
        ((BdSome _ v0 _ _ l r m1 sum bal so bo st bt sot ssum)
          (BdSome _ v0 _ _ l r m1 sum bal so bo (Succ st) (set-bounded _ k1 v two two2 p st r bt abt (half-lt-two k1 d l r m1 dd sum bal (lt-succ-inv (Succ d) m1 lk)))
            (Succ sot) (add-succ-right so st sot ssum)))))))

; size + rest = max with size < max: rest is a successor, so it is what a walk can recurse on
(def-fns _ $ (erased add-room : (erased (Nat) size) (erased (Nat) rest) (erased (Nat) max)
    (subterm erased (Add size rest max) sum) (erased (Lt size max) lt) ->
    (erased (Nat) rest2) (erased (Add (Succ size) rest2 max) sum2) (erased (Lt rest2 rest) less))
  (match erased sum _
    ((AddZero _)
      (let-match erased lt (LtZ b2))
      (values b2 (AddSucc (Zero) b2 b2 (AddZero b2)) (lt-succ b2)))
    ((AddSucc a b c q)
      (let ((erased rest2) (erased sum2) (erased less)) (add-room a b c q (lt-succ-inv a c lt)))
      (values rest2 (AddSucc (Succ a) rest2 c sum2) less))))

; the whole step: insert a fresh key and hand back the strictly smaller measure
(def-fns _ $ (many seen-add : (erased Type V) (many (Nat) k) (many V v) (many (IdMap V) m)
    (erased (Nat) size) (erased (Nat) rest) (erased (Nat) max) (erased (Bounded V m size max) bd)
    (erased (Add size rest max) sum) (erased (Absent V k m) ab) (erased (Lt k max) lk) ->
    (many (IdMap V) m2) (erased (Nat) rest2) (erased (Bounded V m2 (Succ size) max) bd2)
    (erased (Add (Succ size) rest2 max) sum2) (erased (Lt rest2 rest) less))
  (let ((many m2) (erased sa)) (idmap-set-at _ k v m))
  (let ((erased bd2)) (set-bounded _ k v m m2 sa size max bd ab lk))
  (let ((erased rest2) (erased sum2) (erased less))
    (add-room size rest max sum (lt-succ-inv size max (bounded-le _ m2 (Succ size) max bd2))))
  (values m2 rest2 bd2 sum2 less))

; ---- A generic merge sort, in the shape of tests/map.sl's factory: the comparison is a parameter,
; so the sort sits above its level and the factory mints the level relating them. The split is a
; Braun-shaped pile built by insertion.

(def-adts $ (Pile : (Type A) -> Type)
  enum
  (many PLeaf : (erased Type A) -> (Pile A))
  (many PNode : (erased Type A) (many A x) (many (Pile A) l) (many (Pile A) r) -> (Pile A)))

(def-fns _ $ (many pile-unwind : (erased Type A) (subterm many (Pile A) frames) (many (Pile A) t) -> (many (Pile A) r))
  (match many frames _
    ((PLeaf _) t)
    ((PNode _ x l up) (tail (pile-unwind A up (PNode A x t l))))))

(def-fns _ $ (many pile-add : (erased Type A) (many A x) (subterm many (Pile A) t) (many (Pile A) frames) -> (many (Pile A) r))
  (match many t _
    ((PLeaf _) (pile-unwind A frames (PNode A x (PLeaf A) (PLeaf A))))
    ((PNode _ y l rr) (tail (pile-add A y rr (PNode A x l frames))))))

(def-fns _ $ (many pile-of : (erased Type A) (subterm many (List A) xs) (many (Pile A) t) -> (many (Pile A) r))
  (match many xs _
    ((Nil _) t)
    ((Cons _ x rest) (tail (pile-of A rest (pile-add A x t (PLeaf A)))))))

(def-adts $ (PileWeight : (Type A) ((Pile A) t) ((Nat) n) -> Type)
  enum
  (many PwLeaf : (erased Type A) -> (PileWeight A (PLeaf A) (Zero)))
  (many PwNode : (erased Type A) (erased A x) (erased (Pile A) l rr) (erased (Nat) a b n)
     (erased (PileWeight A l a) p) (erased (PileWeight A rr b) q) (erased (Add (Succ a) (Succ b) n) s) -> (PileWeight A (PNode A x l rr) n)))

(def-fns _ $ (erased pile-weight : (erased Type A) (subterm erased (Pile A) t) -> (erased (Nat) n) (erased (PileWeight A t n) p))
  (let-match erased t (PNode _ x l rr) ((PLeaf _) (values (Zero) (PwLeaf _))))
  (let ((erased a) (erased p)) (pile-weight _ l))
  (let ((erased b) (erased q)) (pile-weight _ rr))
  (let ((erased n) (erased s)) (add (Succ a) (Succ b)))
  (values n (PwNode _ x l rr a b n p q s)))

(def-adts $ (SortFrames : (Type A) ((Nat) n) -> Type)
  enum
  (many PsTop : (erased Type A) -> (SortFrames A (Zero)))
  (many PsLeft : (erased Type A) (many A x) (many (Pile A) rr) (many (List $ Pair A $ List A) rights) (erased (Nat) a b n) (erased (PileWeight A rr a) p)
     (many (SortFrames A b) up) (erased (Add (Succ a) b n) s) -> (SortFrames A n)))

(def-fns _ $ (many sort-factory : (erased (Level) M) ->
    (erased (Level) L)
    (many (Fn L (erased Type A)
              (many (Fn M (many A x) (many A y) -> (many (Bool) b)) leq)
              (many (List A) xs) ->
              (many (List A) ys))
          sorted))
  ; lexicographic: the first list shrinks, or it passes on unchanged and the second shrinks
  ; [acc] the output so far, newest first, so the merge itself runs in constant stack
  (def-fns _ $ (many merge : (erased Type A)
      (many (Fn M (many A x) (many A y) -> (many (Bool) b)) leq)
      (subterm many (List A) xs) (subterm many (List A) ys) (many (List A) acc) -> (many (List A) zs))
    (let-match many xs (Cons _ x xr) ((Nil _) (tail (list-rev-onto A acc ys))))
    (let-match many ys (Cons _ y yr) ((Nil _) (tail (list-rev-onto A acc xs))))
    (match many (leq x y) (((List A) _))
      ((BTrue) (tail (merge A leq xr ys (Cons A x acc))))
      ((BFalse) (tail (merge A leq xs yr (Cons A y acc))))))
  (def-fns _ $ (many pile-combine : (erased Type A)
      (many (Fn M (many A x) (many A y) -> (many (Bool) b)) leq)
      (subterm many (List $ Pair A $ List A) rights) (many (List A) v) -> (many (List A) r))
    (let-match many rights (Cons _ f rest) ((Nil _) v))
    (let-match many f (MkPair _ _ x ls))
    (tail $ pile-combine A leq rest $ merge A leq (Cons A x $ Nil A) (merge A leq ls v (Nil A)) (Nil A)))
  (def-fns _ $ (many pile-sort : (erased Type A)
      (many (Fn M (many A x) (many A y) -> (many (Bool) b)) leq)
      (subterm erased (Nat) fuel) (many (Pile A) t) (many (List $ Pair A $ List A) rights)
      (erased (Nat) a b) (erased (PileWeight A t a) p) (many (SortFrames A b) frames) (erased (Add a b fuel) s) -> (many (List A) r))
    (let-match many t (PNode _ x l rr)
      ((PLeaf _)
        (let-match erased p (PwLeaf _))
        (let ((many v)) (pile-combine A leq rights (Nil A)))
        (let-match many frames (PsLeft _ y r2 rights2 a2 b2 _ p2 up s2) ((PsTop _) v))
        (let ((erased f) (erased t2) (erased lt)) (walk-resume b fuel a2 b2 s s2))
        (tail $ pile-sort A leq (subterm (lt-subterm f fuel lt)) f r2 (Cons _ (MkPair _ _ y v) rights2) a2 b2 p2 up t2)))
    (let-match erased p (PwNode _ _ _ _ ka kb _ pl pr sk))
    (let ((erased nb) (erased f) (erased t2) (erased u) (erased lt)) (walk-enter ka kb a b fuel sk s))
    (tail $ pile-sort A leq (subterm (lt-subterm f fuel lt)) f l (Nil _) ka nb pl (PsLeft _ x rr rights kb b nb pr frames t2) u))
  (def-fns _ $ (many sort : (erased Type A)
      (many (Fn M (many A x) (many A y) -> (many (Bool) b)) leq)
      (many (List A) xs) -> (many (List A) ys))
    (let ((many t)) (pile-of A xs (PLeaf A)))
    (let ((erased n) (erased p)) (pile-weight _ t))
    (pile-sort A leq n t (Nil _) n (Zero) p (PsTop _) (add-zero-right n)))
  (values (level-of sort) sort))
