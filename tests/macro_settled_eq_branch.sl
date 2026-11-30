; needs: ../std/macro
; expect: 0
(def-fns _ $ (many idb : (many (Bool) x) -> (many (Bool) y)) x)
(let ((many b)) (idb (BTrue)))
(let ((many bt)) (BTrue))
(def-fns _ $ (many probe-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) _args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (let ((unique mw1) (many e)) (settled-eq _ _ _ _ _ _ mw (settled-of erased b) (settled-of erased bt)))
  (let ((unique mw2) (many x)) (nat-raw mw1 here $ match many e (((Nat) k)) ((ESome _ _) 1) ((ENone _) 0)))
  (values mw2 $ Cons _ x $ Nil _))
(let ((many probe)) (MkMacro _ probe-fn))
(match many b (((Nat) n))
  ((BTrue) (probe))
  ((BFalse) 7))
