; A long list prints along its last field, each `$` level closing nothing (sections 2, 45).
(def-fns _ $ (many build : (subterm many (Nat) n) (many (List (Nat)) acc) -> (many (List (Nat)) r))
  (match many n _ ((Zero) acc) ((Succ k) (tail $ build k (Cons _ 0 acc)))))

(build (nat-mul 400 500) (Nil _))
; expect: (Cons _ 0 $ Cons _ 0 $ <**> $ Cons _ 0 $ Nil _)
