; error: `u` is `Hypothetical`, and a handle names a `Settled` entry
(def-adts $ (Box : -> Type) enum (many MkBox : (many (Nat) n) -> (Box)))
(let ((many b)) (MkBox 0))
(def-fns _ $ (many f : -> (many (Nat) r))
  (let-match erased b (MkBox n u))
  (let ((many h)) (settled-of erased u))
  0)
