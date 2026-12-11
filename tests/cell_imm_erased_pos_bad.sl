; error: `imm` marks a store, and an erased position performs none
(def-adts $ (Color : -> Type) enum (many Red : -> (Color)) (many Green : -> (Color)))
(def-adts $ (Box : -> Type) enum (many MkBox : (many (Color) c) -> (Box)))
(def-fns _ $ (erased f : (erased (Cell MkBox vacant-slot) u) -> (erased (Box) r))
  (u (imm (ImmVacant) (ImmVacant)) (Red)))
