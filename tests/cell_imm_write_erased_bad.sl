; error: `imm` marks a store, and an erased position performs none
(def-adts $ (Box : -> Type) enum (many MkBox : (many (Slot) s) -> (Box)))
(def-fns _ $ (erased f : (erased (Cell MkBox vacant-slot) u) -> (erased (Cell MkBox vacant-slot) r))
  (cell-write erased u (MkBox (imm (ImmVacant) (ImmVacant)) vacant-slot)))
