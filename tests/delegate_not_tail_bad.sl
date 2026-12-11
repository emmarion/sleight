; A `delegate` call that is not in tail position.
(def-fns _ $ (many g : (many (Nat) x) -> (many (Nat) r)) x)
(def-fns _ $ (many f at g : (many (Nat) x) -> (many (Nat) r))
  (let ((many _)) (Zero))
  (delegate (g x)))
(f 5)
; error: tests/delegate_not_tail_bad.sl:3:14: error: a `delegate`-marked call is not in tail position
