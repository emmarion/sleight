; error: `(slot-of k)` is erased, as the handle to 5 is, and stands in a non-erased position
(let ((many k)) 5)
(def-fns _ $ (many m-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) _args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (values mw $ Cons _ (RawList here $ Cons _ (RawSymbol here (SName "slot-of"))
    $ Cons _ (RawSettled here _ _ _ (settled-of erased k)) $ Nil _) $ Nil _))
(let ((many use-slot)) (MkMacro _ m-fn))
(use-slot)
