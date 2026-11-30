; externs: only
; expect: (Cons _ 77 $ Cons _ 71 $ Nil _)
(def-fns _ $ (many tag-of : (many (Special) x) -> (many (Nat) n))
  (match many x _
    ((#"%slot-eq") (coerce x (coercible-tag (Shared) #"%slot-eq")))
    ((#"%place-at") (coerce x (coercible-tag (Shared) #"%place-at")))
    (else 0)))
(Cons _ (tag-of slot-eq) $ Cons _ (tag-of place-at) $ Nil _)
