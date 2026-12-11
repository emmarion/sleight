(def-adts $ (Box : -> Type) enum (many MkBox : (many (Nat) n) -> (Box)))
(def-fns _ $ (many test : (unique (Cell MkBox vacant-slot) u) -> (many (Slot) r))
  (cell-match unique u (((Slot) r)) (MkBox s)
    (dump-context)
    s))
(Zero)
; error: in scope, newest first (8 entries
; error: slots, the entries at one slot: {u, __1}
