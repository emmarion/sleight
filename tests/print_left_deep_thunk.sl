; A value 200000 deep in its first field, built and printed by compiled code through a final thunk (section 27).
(def-adts $ (Snoc : -> Type)
  enum
  (many Lin : -> (Snoc))
  (many Snc : (many (Snoc) init) (many (Nat) last) -> (Snoc)))

(def-fns _ $ (many grow : (subterm many (Nat) n) (many (Snoc) acc) -> (many (Snoc) r))
  (match many n _ ((Zero) acc) ((Succ k) (tail $ grow k (Snc acc 0)))))

(def-fns _ $ (many deep : -> (many (Snoc) r))
  (grow (nat-mul 400 500) (Lin)))

deep
; expect: (Snc (Snc (Snc <**> 0) 0) 0)
