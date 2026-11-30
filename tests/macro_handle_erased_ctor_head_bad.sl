; needs: ../std/macro
; error: a handle to `B`, made `erased`, used in a non-erased position
(def-adts $ (D : -> Type) enum (many A : -> (D)) (many B : (many (Nat) n) -> (D)))
(def-fns _ $ (many mac-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (values mw $ Cons _ (RawList here $ Cons _ (RawSettled here _ _ _ (settled-of erased B)) args) $ Nil _))
(let ((many mac)) (MkMacro _ mac-fn))
(mac 3)
