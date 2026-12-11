; expect: 0
(def-fns _ $ (many atfn-via-eq :
    (erased (Level) L)
    (erased (Fn L (many (Nat) x) -> (many (Nat) y at x)) g)
    (erased Type A)
    (erased (Eq Type A (AtFn (Fn L (many (Nat) x) -> (many (Nat) y at x)) g)) eq)
    (erased A _) ->
    (erased (AtFn (Fn L (many (Nat) x) -> (many (Nat) y at x)) g) q))
  (let-match erased eq (Refl _ _))
  (at-fn-of g))
(def-fns _ $ (many delegate-via-eq :
    (erased (Level) L)
    (erased (Fn L (many (Nat) x) -> (many (Nat) y)) g)
    (erased (Fn L (many (Nat) x) -> (many (Nat) y)) h)
    (erased Type A)
    (erased (Eq Type A (Delegate (Shared) (Fn L (many (Nat) x) -> (many (Nat) y)) h (Shared) (Fn L (many (Nat) x) -> (many (Nat) y)) g)) eq)
    (erased A _) ->
    (erased (Delegate (Shared) (Fn L (many (Nat) x) -> (many (Nat) y)) h (Shared) (Fn L (many (Nat) x) -> (many (Nat) y)) g) q))
  (let-match erased eq (Refl _ _))
  (delegate-of h))
0
