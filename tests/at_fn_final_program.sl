; exit: 3
(def-lvl L)
(def-fns _ $ (many at pass-prog : (unique (Program L) p) -> (unique (Program L) r at p)) p)
(let ((many code)) (MkU8 3 (prove-literal-lt 3 u8-modulus)))
(let ((unique p)) (Exit L code))
(at erased (pass-prog p))
