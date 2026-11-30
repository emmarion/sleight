(def-fns _ $ (many f : (many (Nat) e) -> (many (Nat) r))
  (let ((erased p)) (coercible-refl _ e))
  e)
(f (Zero))
; error: tests/coercible_refl_unsolved_bad.sl:2:21: error: cannot infer `__?1` in `(Coercible __?1 (Nat) e __?1 (Nat) e)`
