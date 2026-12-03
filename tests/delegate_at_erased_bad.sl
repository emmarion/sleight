; error: `at` needs a variable declared `many` or `unique`
(def-fns _ $ (many foo : (many (Nat) n) -> (many (Nat) m)) (Succ n))
(let ((erased foo-erased)) foo)
(def-fns _ $ (many bar at foo-erased : (many (Nat) n) -> (many (Nat) m)) (delegate (foo n)))
(bar 5)
