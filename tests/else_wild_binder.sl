; expect: 2
(def-adts $ (D : -> Type) enum (many A : -> (D)) (many B : (many (Nat) n) -> (D)))
(def-fns _ $ (many f : (many (D) x) -> (many (Nat) r))
  (match many x (((Nat) r)) ((A) 1) (else _ 2)))
(f (B 0))
