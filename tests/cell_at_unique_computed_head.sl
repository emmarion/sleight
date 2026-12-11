; exit: 3
(let ((many three-u8)) (MkU8 3 (prove-literal-lt 3 u8-modulus)))
(def-lvl L)
(def-fns _ $ (many mk : -> (unique (Cell Exit (slot-of three-u8)) u))
  (let ((unique c)) (cell-alloc Exit))
  (cell-write unique c (Exit (slot-of three-u8))))
(at unique ((mk) L three-u8))
