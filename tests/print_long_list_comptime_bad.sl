; A comptime-match mismatch on a 200000-element list prints the whole list in its message (section 28).
(def-fns _ $ (many build : (subterm many (Nat) n) (many (List (Nat)) acc) -> (many (List (Nat)) r))
  (match many n _ ((Zero) acc) ((Succ k) (tail $ build k (Cons _ 0 acc)))))

(comptime-match many (build 200000 (Nil _)) (Nil _))
; error: `comptime-match`: expected `Nil`, got `(Cons _ 0 $ Cons _ 0 $ Cons _ 0 $
; error: $ Cons _ 0 $ Cons _ 0 $ Nil _)`
