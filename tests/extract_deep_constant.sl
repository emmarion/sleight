; A 200000-element list settled in run position and walked by compiled code, so the extracted program holds it as a constant (sections 27, 29).
; externs: only
(def-fns _ $ (many build : (subterm many (Nat) n) (many (List (Nat)) acc) -> (many (List (Nat)) r))
  (match many n _ ((Zero) acc) ((Succ k) (tail $ build k (Cons _ k acc)))))

(let ((many xs)) (build (nat-mul 400 500) (Nil _)))

(def-fns _ $ (many sum : (subterm many (List (Nat)) l) (many (Nat) acc) -> (many (Nat) n))
  (match many l _ ((Nil _) acc) ((Cons _ k rest) (tail $ sum rest (nat-add k acc)))))

(def-fns _ $ (many total : -> (many (Nat) n))
  (sum xs 0))

total
; expect: 19999900000
