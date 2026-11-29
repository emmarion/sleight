(def-fns _ $ (many f : (many (Nat) n) -> (many (Nat) r))
  (match many n _ ((Succ k) 1) (() 1)))
; error: tests/branch_pattern_empty_bad.sl:2:33: error: malformed pattern
