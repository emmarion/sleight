(def-fns _ $ (many f : (many (Nat) n) -> (many (Nat) r))
  (match many n _ ((Succ k) 1) (absurd (Zero))))
; error: tests/absurd_branch_no_body_bad.sl:2:40: error: a body needs a final expression
