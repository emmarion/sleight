(def-fns _ $ (many f : (subterm many (Nat) n) -> (many (Nat) r))
  (tail (match many n _
    ((Zero) (Zero))
    ((Succ m) (tail (f m))))))

(f (Succ (Zero)))
; error: tests/tail_match_bad.sl:2:3: error: `tail` marks a function call, not `(match many n _ ((Zero) (Zero)) ((Succ m) (tail (f m))))`
