; expect: 5
(def-fns _ $ (many run : -> (many (Nat) r))
  (let ((many _)) (nat-cmp 3 4))
  (let ((many _)) (str-cmp "a" "b"))
  5)
run
