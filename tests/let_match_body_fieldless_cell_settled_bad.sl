; error: `u` is `Hypothetical`, and a handle names a `Settled` entry
(def-adts $ (E : -> Type) enum (many MkE : -> (E)))
(let ((many b)) (MkE))
(def-fns _ $ (many f : -> (many (Nat) r))
  (let-match erased b (MkE u))
  (let ((many h)) (settled-of erased u))
  0)
