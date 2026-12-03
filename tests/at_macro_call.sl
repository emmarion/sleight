; expect: 5
(def-fns _ $ (many at noop : (many (Nat) x) -> (many (Nat) r at x))
  x)
(def-fns _ $ (many id-mac-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) _here) (many (List $ Raw) args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (values mw args))
(let ((many id-mac)) (MkMacro _ id-mac-fn))
(def-fns _ $ (many test : (many (Nat) x) -> (many (Nat) r at x))
  (at erased (id-mac (noop x))))
(test 5)
