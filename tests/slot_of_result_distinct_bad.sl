; error: type mismatch: expected `(Eq (Slot) <**>)`
(def-fns _ $ (many go : (erased (Nat) a) -> (erased (Nat) x) (erased (Nat) y) (erased (Eq (Slot) (slot-of x) (slot-of y)) p))
  (let ((erased s)) (Succ a))
  (values s (Succ a) (Refl (Slot) (slot-of s))))
0
