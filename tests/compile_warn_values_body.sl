; expect: 0
; warns: tests/compile_warn_values_body.sl:4:3: warning: hello
(def-fns _ $ (many f : -> (many (Nat) r))
  (compile-warn (values "hello"))
  (Zero))
(f)
