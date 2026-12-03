; expect: (MkPair _ _ (More _ $ More _ $ Done _) $ MkPair _ _ (SMore _ 1 $ SMore _ (MkPair _ _ 2 3) $ SEnd _) $ Go _ 5 $ Go _ 6 $ Halt _)
(def-adts ((Nest : (Type a) -> Type) enum
  (many Done : (erased Type a) -> (Nest a))
  (many More : (erased Type a) (many (Nest (Maybe a)) x) -> (Nest a))))
(def-adts ((Seq : (Type a) -> Type) enum
  (many SEnd : (erased Type a) -> (Seq a))
  (many SMore : (erased Type a) (many a x) (many (Seq (Pair a a)) rest) -> (Seq a))))
(def-adts ((Up : ((Nat) n) -> Type) enum
  (many Halt : (erased (Nat) n) -> (Up n))
  (many Go : (erased (Nat) n) (many (Nat) here) (many (Up (Succ n)) next) -> (Up n))))
(def-fns _ $ (many main : -> (many (Pair (Nest (Nat)) $ Pair (Seq (Nat)) (Up 0)) r))
  (MkPair _ _ (More _ $ More _ $ Done _) $ MkPair _ _ (SMore _ 1 $ SMore _ (MkPair _ _ 2 3) $ SEnd _) $ Go _ 5 $ Go _ 6 $ Halt _))
main
