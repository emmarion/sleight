; error: no caller word for `at` `(slot-of b)`
(def-adts $ (Box : -> Type) enum (many MkBox : (many (Nat) n) -> (Box)))
(let ((erased BoxTy)) (Box))
(def-lvl L)
(def-fns _ $ (many m-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) _args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (let ((unique mw1) (many h)) (mint-settled-erased mw _ (settled-of erased BoxTy) (MkBox 99)))
  (values mw1 $ Cons _ (RawSettled here _ _ _ h) $ Nil _))
(let ((many ebox)) (MkMacro _ m-fn))
(let ((erased eb)) (ebox))

(def-fns _ $ (many mk : -> (many (Box) b) (many (Fn L -> (many (Box) r at b)) f) (erased (AtFn _ f) af))
  (let ((many b)) (MkBox 99))
  (def-fns L $ (many at f : -> (many (Box) r at b)) b)
  (values b f (at-fn-of f)))

(def-fns _ $ (many test : (erased (Eq (Slot) (slot-of eb) (slot-of eb)) _dummy) -> (many (Box) r))
  (let ((erased b) (many f) (erased af)) (mk))
  (open-at-fn af)
  (def-fns _ $ (many inner : (erased (Eq (Slot) (slot-of b) (slot-of eb)) seq) -> (many (Box) r))
    (let-match erased seq (Refl _ _))
    (f))
  (MkBox 0))

(Zero)
