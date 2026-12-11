; expect: 0
(def-adts $ (Box : -> Type) enum (many MkBox : (erased (Nat) n) -> (Box)))
(def-adts $ (Two : -> Type) enum (many MkTwo : (many (Nat) a) (many (Nat) b) -> (Two)))
(let ((erased b)) (MkBox 0))
(let-match erased b (MkBox n u))
(let ((many _)) (settled-of erased n))
(let ((many _)) (settled-of erased u))
(let-match erased (MkTwo 1 2) (MkTwo p q v))
(let ((many _)) (settled-of erased p))
(let ((many _)) (settled-of erased q))
(let ((many _)) (settled-of erased v))
0
