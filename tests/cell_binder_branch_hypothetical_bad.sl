; error: `c` is `Hypothetical`, and a handle names a `Settled` entry
(def-adts $ (D : -> Type) enum (many A : -> (D)) (many B : (many (Nat) n) -> (D)))
(def-fns _ $ (many mk : -> (many (D) d)) (A))
(let ((many x)) (mk))
(match many x (((Nat) r))
  ((A c) (let ((erased h)) (settled-of many c)) 0)
  ((B n c) 1))
