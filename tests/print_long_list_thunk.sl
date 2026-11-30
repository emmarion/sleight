; A 200000-element list built and printed by compiled code, through a final thunk (section 27).
(def-fns _ $ (many build : (subterm many (Nat) n) (many (List (Nat)) acc) -> (many (List (Nat)) r))
  (match many n _ ((Zero) acc) ((Succ k) (tail $ build k (Cons _ 0 acc)))))

(def-fns _ $ (many long : -> (many (List (Nat)) r))
  (build (nat-mul 400 500) (Nil _)))

long
; expect: (Cons _ 0 $ Cons _ 0 $ <**> $ Cons _ 0 $ Nil _)
