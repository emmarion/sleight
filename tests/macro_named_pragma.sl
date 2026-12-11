; A macro bound to the name `;!` expands like any other before a list headed by that name is read as a pragma.
(def-fns _ $ (many m-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) _args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (values mw (Cons _ (RawList here (Cons _ (RawSymbol here (SName "Zero")) $ Nil _)) $ Nil _)))
(let ((many #";!")) (MkMacro _ m-fn))
(#";!" anything)
; expect: 0
