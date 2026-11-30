; expect: 7
(def-adts $ (Meters : -> Type) enum newtype (many MkMeters : (many (Nat) n) -> (Meters)))
(def-adts $ (Box : -> Type) enum (many MkBox : (many (Meters) v) -> (Box)))
(def-fns _ $ (many f : (many (Nat) n) (unique (Cell MkBox (slot-of n)) _u) -> (many (Nat) r))
  (let ((erased _)) (_u (at) (MkMeters n)))
  n)
(let ((many n)) 7)
(let ((unique c)) (cell-alloc (MkBox (slot-of n))))
(f n c)
