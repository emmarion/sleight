; A run-position constant holding two equal strings and two equal numbers above 2^62, each computed separately, read by compiled code.
; externs: only
(let ((many xs))
  (Cons _ (MkPair _ _ (str-append "ab" "c") (nat-add 4611686018427387904 5))
    $ Cons _ (MkPair _ _ (str-append "a" "bc") (nat-add 4611686018427387905 4)) $ Nil _))

(def-fns _ $ (many joined : (subterm many (List (Pair (String) (Nat))) l) (many (String) s) (many (Nat) sum) -> (many (String) t) (many (Nat) m))
  (let-match many l (Cons _ p rest) ((Nil _) (values s sum)))
  (let-match many p (MkPair _ _ x k))
  (tail $ joined rest (str-append s x) (nat-add k sum)))

(def-fns _ $ (many main : -> (many (Pair (List (Pair (String) (Nat))) (Pair (String) (Nat))) r))
  (let ((many s) (many m)) (joined xs "" 0))
  (MkPair _ _ xs $ MkPair _ _ s m))

main
; expect: (MkPair _ _ (Cons _ (MkPair _ _ "abc" 4611686018427387909) $ Cons _ (MkPair _ _ "abc" 4611686018427387909) $ Nil _) $ MkPair _ _ "abcabc" 9223372036854775818)
