; A run-position constant holding closures that captured a tagged, a newtype and an extern constructor and apply them, read by compiled code.
(def-adts $ (Shape : -> Type) enum
  (many Dot : -> (Shape))
  (many Seg : (many (Nat) n) -> (Shape)))
(def-adts $ (Meters : -> Type) enum newtype
  (many MkMeters : (many (Nat) n) -> (Meters)))
(def-fns _ $ (many maker : (erased (TyCtor -> Type) T) (many (ValCtor (many (Nat) n) -> (T)) c) -> (erased (Level) L) (many (Fn L (many (Nat) n) -> (many (T) t)) f))
  (def-fns _ $ (many make : (many (Nat) n) -> (many (T) t)) (c n))
  (values (level-of make) make))
(let ((erased L1) (many seg)) (maker Shape Seg))
(let ((erased L2) (many meters)) (maker Meters MkMeters))
(let ((erased L3) (many succ)) (maker Nat Succ))
(def-fns _ $ (many main : -> (many (Pair (Pair (Shape) (Meters)) (Nat)) r))
  (MkPair _ _ (MkPair _ _ (seg 4) (meters 5)) (succ 6)))
main
; expect: (MkPair _ _ (MkPair _ _ (Seg 4) $ MkMeters 5) 7)
