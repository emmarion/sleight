; needs: ../std/macro
; expect: 3
(def-macro (two-args _args) (qq 3 4))
(def-fns _ $ (many at first : (many (Nat) x) (many (Nat) _y) -> (many (Nat) r at x)) x)
(at erased (first (two-args)))
