; error: type mismatch: expected `(Eq (Slot) __1 __2)`
(def-fns _ $ (many go : (erased (Nat) a) -> (erased (Nat) x) (erased (Nat) y) (erased (Eq (Slot) (slot-of x) (slot-of y)) p))
  (values (Succ a) (Succ _) (Refl (Slot) _)))
0
