; error: type mismatch
(def-fns _ $ (many go : -> (erased (List (Slot)) xs) (erased (Eq (List (Slot)) xs (Cons (Slot) (slot-of xs) (Nil (Slot)))) p))
  (values (Cons (Slot) _ (Nil (Slot))) (Refl (List (Slot)) _)))
0
