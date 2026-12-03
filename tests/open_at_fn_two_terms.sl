; expect: 0
(def-fns _ $ (many f :
    (erased (AtFn (Nat) (Zero)) p1)
    (erased (AtFn (Nat) (Succ (Zero))) p2)
    -> (many (Nat) n))
  (open-at-fn p1)
  (open-at-fn p2)
  0)
0
