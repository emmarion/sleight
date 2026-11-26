(def-fns _ $ (many asmoke10 : -> (many (Res (Span l3 (MkConf (Zero) (Nil (Bool)) (BFalse) (Nil (Bool))) 10000)) r))
  (let ((many left) (erased e) (unique a) (erased ch)) (a10run _ 3000000 _ (aq-new) (rch0 l3)))
  (let ((many e2) (unique _)) (aq-rq e a))
  (let-match many (span-check l3 10000 e2 ch) (SpOk _ _ _ sp) ((SpLow _ _ _ got) (RFail _)))
  (ROk _ sp))
(let ((many sres)) (native-compute asmoke10))
(comptime-match many sres (ROk _ sp))

(def-fns _ $ (erased bound : (erased (Nat) k) (erased (HaltsAt l3 (MkConf (Zero) (Nil (Bool)) (BFalse) (Nil (Bool))) k) h) -> (erased (Lt 10000 k) p))
  (span-bound l3 _ 10000 k sp h))

(goal erased (NoHaltBelow l3 (MkConf (Zero) (Nil (Bool)) (BFalse) (Nil (Bool))) 10000))
(qed (MkNHB l3 _ 10000 (level-of bound) bound))
