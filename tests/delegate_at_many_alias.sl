; expect: 6
(def-fns _ $ (many foo : (many (Nat) n) -> (many (Nat) m)) (Succ n))
(let ((many foo2)) foo)
(def-fns _ $ (many bar at foo2 : (many (Nat) n) -> (many (Nat) m)) (delegate (foo n)))
(bar 5)
