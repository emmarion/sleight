(def-fns _ $ (many f : (erased (Sharing) s) (many (Nat) n) -> (many (Nat) r))
  (coerce n (coercible-refl s n)))
; error: tests/coerce_side_var_bad.sl:2:3: error: `coerce` needs a canonical `Unique` or `Shared` side, got `s`
