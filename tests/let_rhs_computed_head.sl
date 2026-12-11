; expect: 6
; A computed head in the final expression of a `let`'s right-hand side, inside a body, calling a closure
; that reads an entry the right-hand side's own statement binds.
(def-lvl L1)
(def-fns _ $ (many id-fn : (many (Nat) x) -> (many (Fn L1 (many (Nat) y) -> (many (Nat) z)) f))
  (def-fns L1 $ (many addx : (many (Nat) y) -> (many (Nat) z)) (nat-add x y))
  addx)
(def-fns _ $ (many test : (many (Nat) n) -> (many (Nat) r))
  (let ((many res))
    (let ((many a)) (Succ n))
    ((id-fn a) (Zero)))
  res)
(test 5)
