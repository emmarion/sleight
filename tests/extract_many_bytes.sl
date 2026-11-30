; A run-position constant holding 40000 distinct byte strings, extracted and read by compiled code.
; externs: only
(def-adts $ (SomeBytes : -> Type)
  enum
  (many MkSomeBytes : (erased (List (U8)) xs) (many (Bytes xs) b) -> (SomeBytes)))

(def-fns _ $ (many build : (subterm many (Nat) n) (many (List (SomeBytes)) acc) -> (many (List (SomeBytes)) r))
  (let-match many n (Succ k) ((Zero) acc))
  (let ((erased _) (unique b) (erased _)) (str-bytes-copy (nat-str k)))
  (tail $ build k (Cons _ (MkSomeBytes _ (share b)) acc)))

(let ((many bs)) (build (nat-mul 200 200) (Nil _)))

(def-fns _ $ (many total : (subterm many (List (SomeBytes)) l) (many (Nat) acc) (many (String) last) -> (many (Nat) n) (many (String) s))
  (let-match many l (Cons _ sb rest) ((Nil _) (values acc last)))
  (let-match many sb (MkSomeBytes _ b))
  (let ((many len) (erased _)) (bytes-length-many _ b))
  (let ((many s) (erased _)) (bytes-str _ b))
  (tail $ total rest (nat-add len acc) s))

(def-fns _ $ (many main : -> (many (Pair (Nat) (String)) r))
  (let ((many n) (many s)) (total bs 0 ""))
  (MkPair _ _ n s))

main
; expect: (MkPair _ _ 188890 "39999")
