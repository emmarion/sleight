; expect: (MkPair _ _ 1 2)
(let ((unique u)) (MkPair _ _ 1 2))
(def-fns _ $ (many m-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) _args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (values mw $ Cons _ (RawList here $ Cons _ (RawSymbol here $ SName "share") $ Cons _ (RawSettled here _ _ _ (settled-of unique u)) $ Nil _) $ Nil _))
(let ((many shared-u)) (MkMacro _ m-fn))
(let ((many s)) (shared-u))
s
