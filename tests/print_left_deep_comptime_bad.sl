; A comptime-match mismatch on a value 200000 deep in its first field prints it whole (section 28).
(def-adts $ (Snoc : -> Type)
  enum
  (many Lin : -> (Snoc))
  (many Snc : (many (Snoc) init) (many (Nat) last) -> (Snoc)))

(def-fns _ $ (many grow : (subterm many (Nat) n) (many (Snoc) acc) -> (many (Snoc) r))
  (match many n _ ((Zero) acc) ((Succ k) (tail $ grow k (Snc acc 0)))))

(comptime-match many (grow 200000 (Lin)) (Lin))
; error: `comptime-match`: expected `Lin`, got `(Snc (Snc (Snc (Snc
; error: (Snc (Snc (Lin) 0) 0) 0)
; error: 0) 0) 0)`
