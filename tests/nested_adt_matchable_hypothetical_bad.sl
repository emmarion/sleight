; error: `m` is `Hypothetical`, and a handle names a `Settled` entry
(def-fns _ $ (many leak : -> (many (Nat) r))
  (def-adts $ (LocalT : -> Type) enum (many MkLocal : -> (LocalT)))
  (let ((many m)) (matchable-of LocalT))
  (let ((many h)) (settled-of many m))
  (let ((many th)) (settled-type _ _ _ h))
  (Zero))
(leak)
