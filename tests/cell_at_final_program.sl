; exit: 3
(def-lvl L)
(let ((many code)) (MkU8 3 (prove-literal-lt 3 u8-modulus)))
(let ((unique c)) (cell-alloc Exit))
(let ((unique c2)) (cell-write unique c (Exit (slot-of code))))
(at unique (c2 L code))
