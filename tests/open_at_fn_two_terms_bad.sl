; error: branch `Succ` is not refuted
(def-fns _ $ (many f :
    (many (Nat) x)
    (erased (AtFn (Nat) x) p1)
    (erased (AtFn (Nat) (Zero)) p2)
    -> (many (Nat) n))
  (open-at-fn p1)
  (open-at-fn p2)
  (match many x (((Nat) _))
    ((Zero) 0)
    (absurd Succ)))
0
