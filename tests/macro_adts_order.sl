; needs: ../std/macro
; expect: (MkPair _ _ (Cons _ (aHHHUUSU) $ Cons _ (pHHU) $ Nil _) $ MkPair _ _ (bHHSH) $ MkPair _ _ (zSSS) "qHHUS")
(def-fns _ $ (many letters : (unique (MacroWorld) mw at vacant-slot) (subterm many (List $ Raw) xs) ->
    (unique (MacroWorld) mw2 at mw) (many (String) s))
  (let-match many xs (Cons _ x rest) ((Nil _) (values mw "")))
  (let-match many x (RawSymbol _ sym) (else (values mw "?")))
  (let ((unique mw1) (many r)) (resolve mw sym))
  (let ((unique mw2) (many s)) (notail $ letters mw1 rest))
  (values mw2 $ str-append (match many r (((String) _)) ((RSettled _ _ _ _) "S") ((RHypothetical) "H") ((RUnbound) "U")) s))
(def-fns _ $ (many nullary : (many (Pos) p) (many (Raw) name) (many (Raw) ty) -> (many (Raw) r))
  (RawList p $ Cons _ (RawSymbol p $ SName "many") $ Cons _ name $ Cons _ (RawSymbol p $ SName ":") $ Cons _ (RawSymbol p $ SName "->") $
    Cons _ (RawList p $ Cons _ ty $ Nil _) $ Nil _))
(def-fns _ $ (many tag-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (let-match many args (Cons _ ty more) ((Nil _) (values mw (Nil _))))
  (let-match many more (Cons _ pre syms) ((Nil _) (values mw (Nil _))))
  (let-match many pre (RawSymbol _ ps) (else (values mw (Nil _))))
  (let-match many ps (SName p) (else (values mw (Nil _))))
  (let ((unique mw1) (many s)) (letters mw syms))
  (values mw1 $ Cons _ (nullary here (RawSymbol here $ SName $ str-append p s) ty) $ Nil _))
(let ((many tag)) (MkMacro _ tag-fn))
(def-fns _ $ (many pair-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (let-match many args (Cons _ ty more) ((Nil _) (values mw (Nil _))))
  (let-match many more (Cons _ name _) ((Nil _) (values mw (Nil _))))
  (values mw $ Cons _ (nullary here name ty) $ Cons _ (RawList here $ Cons _ (RawSymbol here $ SName "tag") $ Cons _ ty $
    Cons _ (RawSymbol here $ SName "p") $ Cons _ name $ Cons _ (RawSymbol here $ SName "A2") $ Cons _ (RawSymbol here $ SName "R1") $ Nil _) $ Nil _))
(let ((many pair)) (MkMacro _ pair-fn))
(let ((many R2)) 5)
(def-adts
  ((Foo : -> Type) enum
    (many A1 : -> (Foo))
    (tag Foo a Foo Bar A1 A2 R1 R2 nope)
    (many A2 : -> (Foo))
    (pair Foo P))
  ((Bar : -> Type) enum
    (many R1 : -> (Bar))
    (tag Bar b A1 R1 R2 P)
    (many R2 : -> (Bar))))
(def-adts $ (Baz : -> Type) enum (tag Baz z Foo A1 aHHHUUSU))
(def-fns _ $ (many inner : -> (many (String) s))
  (def-adts $ (Qux : -> Type) enum (many Q1 : -> (Qux)) (tag Qux q Qux Q1 Q2 Foo) (many Q2 : -> (Qux)))
  (match many (qHHUS) _ ((qHHUS) "qHHUS")))
(MkPair _ _ (Cons _ (aHHHUUSU) $ Cons _ (pHHU) $ Nil _) $ MkPair _ _ (bHHSH) $ MkPair _ _ (zSSS) (inner))
; warns: tests/macro_adts_order.sl:39:5: warning: declaration of `R2` shadows a previous binder
; warns: tests/macro_adts_order.sl:29:7: note: shadowed binder is here
