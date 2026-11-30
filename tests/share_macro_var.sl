; expect: (Cons _ 1 $ Nil _)
(def-fns _ $ (many pass : (unique (MacroWorld) mw at vacant-slot) (many (Pos) _here) (many (List $ Raw) args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (values mw args))
(let ((many splice)) (MkMacro _ pass))
(def-fns _ $ (many f : (unique (List (Nat)) x) -> (many (List (Nat)) a) (many (List (Nat)) b))
  (values (share (splice x)) (share x)))
(let ((many _) (many b)) (f (Cons _ 1 (Nil _))))
b
