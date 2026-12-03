; expect: 0
(def-fns _ $ (many use : (many (Fn (level-of flatten) (subterm many (Rope) r) -> (many (String) s) (erased (Flat r s) p)) _f) -> (many (Nat) n))
  0)
(def-fns _ $ (many go : -> (many (Nat) n))
  (use flatten))
go
