; A run-position constant holding 20000 distinct strings, each twice, and numbers above 2^62, extracted and read by compiled code.
; externs: only
(def-fns _ $ (many build : (subterm many (Nat) n) (many (List (Pair (String) (Nat))) acc) -> (many (List (Pair (String) (Nat))) r))
  (let-match many n (Succ k) ((Zero) acc))
  (let ((many s)) (str-append "s" (nat-str k)))
  (tail $ build k (Cons _ (MkPair _ _ s (nat-add k 9000000000000000000)) $ Cons _ (MkPair _ _ s 4611686018427387904) acc)))

(let ((many xs)) (build (nat-mul 200 100) (Nil _)))

(def-fns _ $ (many total : (subterm many (List (Pair (String) (Nat))) l) (many (Nat) len) (many (Nat) sum) (many (String) last) ->
    (many (Nat) n) (many (Nat) m) (many (String) s))
  (let-match many l (Cons _ p rest) ((Nil _) (values len sum last)))
  (let-match many p (MkPair _ _ s k))
  (let ((many n) (erased _)) (str-length s))
  (tail $ total rest (nat-add n len) (nat-add k sum) s))

(def-fns _ $ (many main : -> (many (Pair (List (Nat)) (String)) r))
  (let ((many n) (many m) (many s)) (total xs 0 0 ""))
  (MkPair _ _ (Cons _ n $ Cons _ m $ Nil _) s))

main
; expect: (MkPair _ _ (Cons _ 217780 $ Cons _ 272233720368547958070000 $ Nil _) "s19999")
