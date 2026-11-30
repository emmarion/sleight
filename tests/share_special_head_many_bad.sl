; error: `share` needs a unique value
(def-fns _ $ (many f : -> (many (Nat) r))
  ((share let) ((many x)) 42)
  x)
(f)
