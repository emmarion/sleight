; `share` settles a computed macro head before deciding whether its argument is a variable, so the variable
; the macro returns is shared, not consumed.
(def-fns _ $ (many m-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) _here) (many (List $ Raw) args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (values mw args))
(let ((many id-mac)) (MkMacro _ m-fn))
(def-fns _ $ (many get-mac : -> (many (Macro) m)) id-mac)
(def-adts $ (Box : -> Type) enum (many MkBox : (many (Nat) n) -> (Box)))
(let ((unique u)) (MkBox 5))
(let ((many a)) (share ((get-mac) u)))
(let ((many b)) (share u))
(MkPair _ _ a b)
; expect: (MkPair _ _ (MkBox 5) $ MkBox 5)
