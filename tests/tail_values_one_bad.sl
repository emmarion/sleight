; error: tests/tail_values_one_bad.sl:5:14: error: a `tail`-marked call is not in tail position
(def-lvl L)
(def-fns L $ (many f : (many (Nat) m) -> (many (Nat) r)) (Succ m))
(def-lvl K)
(def-fns K $ (many g : (many (Nat) m) -> (many (Nat) r)) (values (tail (f m))))
(g 3)
