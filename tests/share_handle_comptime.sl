; expect: 1
(def-adts $ (Box : -> Type) enum (many B : (many (Nat) n) -> (Box)))
(let ((unique x)) (B (Succ (Zero))))
(def-fns _ $ (many m-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (values mw $ Cons _ (RawList here $ Cons _ (RawSymbol here $ SName "comptime-match") $ Cons _ (RawSymbol here $ SName "many")
    $ Cons _ (RawList here $ Cons _ (RawSymbol here $ SName "share") $ Cons _ (RawSettled here _ _ _ (settled-of unique x)) $ Nil _) args) $ Nil _))
(let ((many match-x)) (MkMacro _ m-fn))
(match-x (B n))
(let ((many y)) (share x))
n
