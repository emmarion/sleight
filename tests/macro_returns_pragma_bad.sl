; A `;!` list a macro returns is not a pragma (section 4): it is elaborated as any list, so its head is an unbound name.
(def-fns _ $ (many m-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) _args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (values mw (Cons _ (RawList here
    $ Cons _ (RawSymbol here (SName ";!")) $ Cons _ (RawSymbol here (SName "warn")) $ Cons _ (RawSymbol here (SName "Succ"))
    $ Cons _ (RawSymbol here (SName "slow")) $ Nil _) $ Nil _)))
(let ((many mk)) (MkMacro _ m-fn))
(mk)
; error: tests/macro_returns_pragma_bad.sl:8:1: error: unbound name `#";!"`
