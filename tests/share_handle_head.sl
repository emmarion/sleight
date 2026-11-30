; expect: 1
(let ((unique v)) (%values))
(def-fns _ $ (many m-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (values mw $ Cons _ (RawList here $ Cons _ (RawList here $ Cons _ (RawSymbol here $ SName "share") $ Cons _ (RawSettled here _ _ _ (settled-of unique v)) $ Nil _) args) $ Nil _))
(let ((many shared-v)) (MkMacro _ m-fn))
(shared-v (Succ (Zero)))
