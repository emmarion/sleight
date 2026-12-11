; error: `__foo` begins with `__`, which is reserved for the compilers' messages; write it `#"__foo"`
(def-fns _ $ (many #"__foo" : -> (many (Nat) r)) (Zero))
;! warn __foo do not call it
(#"__foo")
