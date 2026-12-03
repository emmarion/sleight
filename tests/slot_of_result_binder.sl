; expect: 0
(def-fns _ $ (many mk : -> (many (Unit) u) (erased (Eq (Slot) (slot-of u) vacant-slot) p))
  (values (MkUnit) (Refl (Slot) vacant-slot)))
(let ((many u) (erased p)) (mk))
(let ((many (Unit) v) (erased (Eq (Slot) (slot-of v) vacant-slot) q)) (values (MkUnit) (Refl (Slot) vacant-slot)))
(let ((many (Unit) w) (erased (Eq (Slot) (slot-of w) vacant-slot) r)) (mk))
(def-fns _ $ (many go : -> (erased (List (Slot)) xs) (erased (Eq (List (Slot)) xs (Cons (Slot) (slot-of xs) (Nil (Slot)))) e))
  (values (Cons (Slot) _ (Nil (Slot))) (Refl (List (Slot)) _)))
0
