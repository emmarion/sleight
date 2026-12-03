; expect: 1
(let ((many x)) 42)
(def-fns _ $ (many test : -> (many (Nat) r))
  (let ((many s)) (slot-of x))
  (let ((many h)) (settled-of many s))
  (let ((many _)) (settled-value _ _ h))
  1)
(test)
