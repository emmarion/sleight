; A value deep in its first field prints with its parens nested (section 45).
(def-adts $ (Snoc : -> Type)
  enum
  (many Lin : -> (Snoc))
  (many Snc : (many (Snoc) init) (many (Nat) last) -> (Snoc)))

(def-fns _ $ (many grow : (subterm many (Nat) n) (many (Snoc) acc) -> (many (Snoc) r))
  (match many n _ ((Zero) acc) ((Succ k) (tail $ grow k (Snc acc 0)))))

(grow (nat-mul 400 500) (Lin))
; expect: (Snc (Snc (Snc <**> 0) 0) 0)
