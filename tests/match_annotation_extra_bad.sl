(def-fns _ $ (many f : (many (Nat) n) -> (many (Nat) r))
  (match many n (((Nat) a) ((Nat) b))
    ((Zero) (values 0 0))
    ((Succ k) (values k k))))
; error: tests/match_annotation_extra_bad.sl:2:3: error: match annotation has more than the 1 entries the position needs
