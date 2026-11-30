(def-fns _ $ (many f : -> (many (Nat) r)) 0)
;! warn f hello 
(f)
; warns: tests/form_feed_pragma_warn.sl:3:2: warning: call of `f`: hello
