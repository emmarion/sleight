(def-fns _ $ (many nat-raw : (unique (MacroWorld) mw at vacant-slot) (many (Pos) p) (many (Nat) n) -> (unique (MacroWorld) mw2 at mw) (many (Raw) r))
  (let ((unique mw1) (many h)) (intern-nat mw n))
  (values mw1 (RawSettled p _ _ _ h)))

(def-fns _ $ (many str-raw : (unique (MacroWorld) mw at vacant-slot) (many (Pos) p) (many (String) s) -> (unique (MacroWorld) mw2 at mw) (many (Raw) r))
  (let ((unique mw1) (many h)) (intern-string mw s))
  (values mw1 (RawSettled p _ _ _ h)))

(def-fns _ $ (many arg-value : (unique (MacroWorld) mw at vacant-slot) (many (Raw) r) (erased Type T) (many (Settled (MErased) Type T) th) ->
    (unique (MacroWorld) mw2 at mw) (many (Maybe T) v))
  (let-match many r (RawSettled _ _ _ _ c) (else (values mw (None _))))
  (let-match many (settled-mult _ _ _ c) (MMany) (else (values mw (None _))))
  (let ((unique mw1) (many e)) (settled-eq _ _ _ _ _ _ mw (settled-type _ _ _ c) th))
  (let-match many e (ESome _ j) ((ENone _) (values mw1 (None _))))
  (let-match erased j (JMRefl _ _))
  (values mw1 (Some _ $ settled-value _ _ c)))

(let ((erased nat-type)) (Nat))

(def-fns _ $ (many arg-nat : (unique (MacroWorld) mw at vacant-slot) (many (Raw) r) -> (unique (MacroWorld) mw2 at mw) (many (Maybe (Nat)) n))
  (arg-value mw r _ (settled-of erased nat-type)))

(let ((erased arg-string-type)) (String))

(def-fns _ $ (many arg-string : (unique (MacroWorld) mw at vacant-slot) (many (Raw) r) -> (unique (MacroWorld) mw2 at mw) (many (Maybe (String)) s))
  (arg-value mw r _ (settled-of erased arg-string-type)))

(def-fns _ $ (many fail-raw : (unique (MacroWorld) mw at vacant-slot) (many (Pos) p) (many (String) s) ->
    (unique (MacroWorld) mw2 at mw) (many (Raw) r))
  (let ((unique mw1) (many m)) (str-raw mw p s))
  (values mw1 $ RawList p $ Cons _ (RawSettled p _ _ _ (settled-of many compile-error)) $ Cons _ m $ Nil _))

(def-fns _ $ (many macro-fail : (unique (MacroWorld) mw at vacant-slot) (many (Pos) p) (many (String) s) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (let ((unique mw1) (many r)) (fail-raw mw p s))
  (values mw1 $ Cons _ r $ Nil _))

(def-fns _ $ (many same-sym : (many (Raw) a) (many (Raw) b) -> (many (Bool) r))
  (let-match many a (RawSymbol _ x) (else (BFalse)))
  (let-match many b (RawSymbol _ y) (else (BFalse)))
  (match many (symbol-eq x y) _ ((ESome _ _) (BTrue)) ((ENone _) (BFalse))))

(def-adts
  ((RawSize : ((Raw) r) ((Nat) n) -> Type)
    enum
    (many RszSymbol : (erased (Pos) pos) (erased (Symbol) s) -> (RawSize (RawSymbol pos s) (Zero)))
    (many RszWild : (erased (Pos) pos) -> (RawSize (RawWild pos) (Zero)))
    (many RszSettled : (erased (Pos) pos) (erased (Mult) m) (erased Type A) (erased A v) (erased (Settled m A v) c)
       -> (RawSize (RawSettled pos m A v c) (Zero)))
    (many RszList : (erased (Pos) pos) (erased (List $ Raw) xs) (erased (Nat) n) (erased (RawsSize xs n) p) -> (RawSize (RawList pos xs) (Succ n))))
  ((RawsSize : ((List $ Raw) xs) ((Nat) n) -> Type)
    enum
    (many RszNil : -> (RawsSize (Nil (Raw)) (Zero)))
    (many RszCons : (erased (Raw) x) (erased (List $ Raw) xs) (erased (Nat) a b n) (erased (RawSize x a) p) (erased (RawsSize xs b) q)
       (erased (Add (Succ a) b n) s) -> (RawsSize (Cons (Raw) x xs) n))))

(def-fns _
  ((erased raw-weight : (subterm erased (Raw) r) -> (erased (Nat) n) (erased (RawSize r n) p))
    (let-match erased r (RawList pos xs)
      ((RawSymbol pos s) (values (Zero) (RszSymbol pos s)))
      ((RawWild pos) (values (Zero) (RszWild pos)))
      ((RawSettled pos m A v c) (values (Zero) (RszSettled pos m A v c))))
    (let ((erased m) (erased q)) (raws-weight xs))
    (values (Succ m) (RszList pos xs m q)))
  ((erased raws-weight : (subterm erased (List $ Raw) xs) -> (erased (Nat) n) (erased (RawsSize xs n) p))
    (let-match erased xs (Cons _ x rest) ((Nil _) (values (Zero) (RszNil))))
    (let ((erased a) (erased p)) (raw-weight x))
    (let ((erased b) (erased q)) (raws-weight rest))
    (let ((erased n) (erased s)) (add (Succ a) b))
    (values n (RszCons x rest a b n p q s))))

(def-adts $ (RawFrames : (Type P) ((Nat) n) -> Type)
  enum
  (many RfTop : (erased Type P) -> (RawFrames P (Zero)))
  (many RfPush : (erased Type P) (many (List $ Raw) rest) (many P extra) (erased (Nat) a b n) (erased (RawsSize rest a) p)
     (many (RawFrames P b) up) (erased (Add (Succ a) b n) s) -> (RawFrames P n)))

(def-fns _ $ (erased raws-skip : (erased (Raw) x) (erased (List $ Raw) rest) (erased (Nat) a b fuel)
    (erased (RawsSize (Cons (Raw) x rest) a) p) (erased (Add a b fuel) s) ->
    (erased (Nat) ar f) (erased (RawsSize rest ar) q) (erased (Add ar b f) t) (erased (Lt f fuel) lt))
  (let-match erased p (RszCons _ _ ax ar _ _ q sx))
  (let-match erased sx (AddSucc _ _ a1 sx1))
  (let-match erased s (AddSucc _ _ f1 s1))
  (let ((erased f) (erased t) (erased u)) (add-reassoc ax ar b a1 f1 sx1 s1))
  (values ar f q t (add-le-left f ax f1 (add-comm ax f f1 u))))

(def-fns _ $ (erased raws-enter : (erased (Pos) pos) (erased (List $ Raw) xs rest) (erased (Nat) a b fuel)
    (erased (RawsSize (Cons (Raw) (RawList pos xs) rest) a) p) (erased (Add a b fuel) s) ->
    (erased (Nat) m ar c f) (erased (RawsSize xs m) q) (erased (RawsSize rest ar) r)
    (erased (Add (Succ ar) b c) t) (erased (Add m c f) u) (erased (Lt f fuel) lt))
  (let-match erased p (RszCons _ _ _ ar _ px r sx))
  (let-match erased px (RszList _ _ m q))
  (let-match erased sx (AddSucc _ _ _ sx1))
  (let-match erased sx1 (AddSucc _ _ a2 sx2))
  (let-match erased s (AddSucc _ _ f1 s1))
  (let-match erased s1 (AddSucc _ _ f2 s2))
  (let ((erased c) (erased t) (erased u)) (add-reassoc m ar b a2 f2 sx2 s2))
  (values m ar (Succ c) f1 q r (AddSucc ar b c t) (add-succ-right m c f2 u) (lt-succ f1)))

(def-fns _ $ (erased raws-resume : (erased (Nat) a b fuel a2 b2) (erased (RawsSize (Nil (Raw)) a) p) (erased (Add a b fuel) s)
    (erased (Add (Succ a2) b2 b) s2) -> (erased (Nat) f) (erased (Add a2 b2 f) t) (erased (Lt f fuel) lt))
  (let-match erased p (RszNil))
  (let-match erased s (AddZero _))
  (let-match erased s2 (AddSucc _ _ f t))
  (values f t (lt-succ f)))

(def-fns _ $ (erased raws-drop : (erased (Nat) a b fuel a2 b2) (erased (RawsSize (Nil (Raw)) a) p) (erased (Add a b fuel) s)
    (erased (Add (Succ a2) b2 b) s2) -> (erased (Lt b2 fuel) lt))
  (let-match erased p (RszNil))
  (let-match erased s (AddZero _))
  (let-match erased s2 (AddSucc _ _ f t))
  (add-le-left b2 a2 f (add-comm a2 b2 f t)))

(def-fns _ $ (many raws-rev-sized : (subterm many (List $ Raw) xs) (many (List $ Raw) acc) (erased (Nat) a b t)
    (erased (RawsSize xs a) p) (erased (RawsSize acc b) q) (erased (Add a b t) s) -> (many (List $ Raw) r) (erased (RawsSize r t) pr))
  (let-match many xs (Cons _ x rest) ((Nil _) (let-match erased p (RszNil)) (let-match erased s (AddZero _)) (values acc q)))
  (let-match erased p (RszCons _ _ ax ar _ px p1 sx))
  (let ((erased c) (erased sc) (erased s2)) (add-reassoc ar (Succ ax) b a t (add-comm (Succ ax) ar a sx) s))
  (tail $ raws-rev-sized rest (Cons _ x acc) ar c t p1 (RszCons x acc ax b c px q sc) s2))

(def-fns _ $ (many raws-reverse : (many (List $ Raw) xs) -> (many (List $ Raw) r) (erased (Nat) n) (erased (RawsSize r n) p))
  (let ((erased n) (erased p)) (raws-weight xs))
  (let ((many r) (erased q)) (raws-rev-sized xs (Nil _) n (Zero) n p (RszNil) (add-zero-right n)))
  (values r n q))

(def-fns _ $ (many same-raws-go : (subterm erased (Nat) fuel) (many (List $ Raw) xs) (many (List $ Raw) ys)
    (erased (Nat) a b) (erased (RawsSize xs a) p) (many (RawFrames (List $ Raw) b) fr) (erased (Add a b fuel) s) -> (many (Bool) out))
  (let-match many xs (Cons _ x xr)
    ((Nil _)
      (let-match many ys (Nil _) ((Cons _ _ _) (BFalse)))
      (let-match many fr (RfPush _ xr2 yr2 a2 b2 _ p2 up s2) ((RfTop _) (BTrue)))
      (let ((erased f) (erased t) (erased lt)) (raws-resume a b fuel a2 b2 p s s2))
      (tail $ same-raws-go (subterm (lt-subterm f fuel lt)) f xr2 yr2 a2 b2 p2 up t)))
  (let-match many ys (Cons _ y yr) ((Nil _) (BFalse)))
  (let-match many x (RawList pos xs2)
    ((RawSymbol _ _)
      (let-match many (same-sym x y) (BTrue) ((BFalse) (BFalse)))
      (let ((erased ar) (erased f) (erased q) (erased t) (erased lt)) (raws-skip x xr a b fuel p s))
      (tail $ same-raws-go (subterm (lt-subterm f fuel lt)) f xr yr ar b q fr t))
    (else (BFalse)))
  (let-match many y (RawList _ ys2) (else (BFalse)))
  (let ((erased m) (erased ar) (erased c) (erased f) (erased q) (erased r) (erased t) (erased u) (erased lt)) (raws-enter pos xs2 xr a b fuel p s))
  (tail $ same-raws-go (subterm (lt-subterm f fuel lt)) f xs2 ys2 m c q (RfPush _ xr yr ar b c r fr t) u))

(def-fns _ $ (many same-raw : (many (Raw) a) (many (Raw) b) -> (many (Bool) r))
  (let ((many xs)) (Cons _ a $ Nil _))
  (let ((erased n) (erased p)) (raws-weight xs))
  (tail $ same-raws-go n xs (Cons _ b $ Nil _) n (Zero) p (RfTop _) (add-zero-right n)))

(def-fns _ $ (many unquote-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) _args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (macro-fail mw here "`~` stands only in a `qq` template"))
(let ((many ~)) (MkMacro _ unquote-fn))

(def-fns _ $ (many unquote-splicing-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) _args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (macro-fail mw here "`~@` stands only in a `qq` template"))
(let ((many ~@)) (MkMacro _ unquote-splicing-fn))

(def-fns _ $ (many raws-append : (many (List $ Raw) xs) (many (List $ Raw) ys) -> (many (List $ Raw) r))
  (let ((many rx) (erased a) (erased p)) (raws-reverse xs))
  (let ((erased b) (erased q)) (raws-weight ys))
  (let ((erased t) (erased s)) (add a b))
  (let ((many r) (erased _)) (raws-rev-sized rx ys a b t p q s))
  r)

(def-adts $ (QqPart : -> Type)
  enum
  (many QqPlain : -> (QqPart))
  (many QqOne : (many (Raw) e) -> (QqPart))
  (many QqSplice : (many (Raw) e) -> (QqPart)))

(def-fns _ $ (many qq-part : (unique (MacroWorld) mw at vacant-slot) (many (Raw) item) -> (unique (MacroWorld) mw2 at mw) (many (QqPart) r))
  (let-match many item (RawList _ xs) (else (values mw (QqPlain))))
  (let-match many xs (Cons _ h r1) ((Nil _) (values mw (QqPlain))))
  (let-match many r1 (Cons _ e r2) ((Nil _) (values mw (QqPlain))))
  (let-match many r2 (Nil _) ((Cons _ _ _) (values mw (QqPlain))))
  (let-match many h (RawSymbol _ s) (else (values mw (QqPlain))))
  (let ((unique mw1) (many res)) (resolve mw s))
  (let-match many res (RSettled _ _ _ c) (else (values mw1 (QqPlain))))
  (let ((unique mw2) (many single)) (settled-eq _ _ _ _ _ _ mw1 c (settled-of many ~)))
  (let-match many single (ENone _) ((ESome _ _) (values mw2 (QqOne e))))
  (let ((unique mw3) (many spliced)) (settled-eq _ _ _ _ _ _ mw2 c (settled-of many ~@)))
  (match many spliced _ ((ESome _ _) (values mw3 (QqSplice e))) ((ENone _) (values mw3 (QqPlain)))))

(def-fns _ $ (many qq-h : (many (Pos) p) (erased (Mult) m) (erased Type T) (erased T t) (many (Settled m T t) h) -> (many (Raw) r))
  (RawSettled p _ _ _ h))

(def-fns _ $ (many qq-call : (many (Pos) p) (many (Raw) f) (many (List $ Raw) xs) -> (many (Raw) r))
  (RawList p $ Cons _ f xs))

(let ((erased qq-pos-type)) (Pos))

(def-fns _ $ (many qq-pos : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (Raw) r) -> (unique (MacroWorld) mw2 at mw) (many (Raw) code))
  (let ((many p)) $ match many r (((Pos) _)) ((RawSymbol q _) q) ((RawWild q) q) ((RawList q _) q) ((RawSettled q _ _ _ _) q))
  (let ((unique mw1) (many h)) (mint-settled mw _ (settled-of erased qq-pos-type) p))
  (values mw1 (RawSettled here _ _ _ h)))

(def-fns _ $ (many qq-ref : (many (Pos) here) (many (Raw) pr) (erased (Mult) m) (erased Type T) (erased T t) (many (Settled m T t) c) -> (many (Raw) r))
  (let ((many tok)) $ match many (settled-mult _ _ _ c) (((Raw) _))
    ((MErased) (qq-h here _ _ _ (settled-of many erased)))
    ((MMany) (qq-h here _ _ _ (settled-of many many)))
    ((MUnique) (qq-h here _ _ _ (settled-of many unique))))
  (qq-call here (qq-h here _ _ _ (settled-of many RawSettled)) $ Cons _ pr $ Cons _ (RawWild here) $ Cons _ (RawWild here) $ Cons _ (RawWild here)
    $ Cons _ (qq-call here (qq-h here _ _ _ (settled-of many settled-of)) $ Cons _ tok $ Cons _ (RawSettled here _ _ _ c) $ Nil _) $ Nil _))

(def-fns _ $ (many qq-cons : (many (Pos) here) (many (Raw) c) (many (Raw) after) -> (many (Raw) r))
  (qq-call here (qq-h here _ _ _ (settled-of many Cons)) $ Cons _ (RawWild here) $ Cons _ c $ Cons _ after $ Nil _))

(def-fns _ $ (many qq-nil : (many (Pos) here) -> (many (Raw) r))
  (qq-call here (qq-h here _ _ _ (settled-of many Nil)) $ Cons _ (RawWild here) $ Nil _))

(def-adts $ (QqStep : ((Raw) t) -> Type)
  enum
  (many QqEmit : (erased (Raw) t) (many (Raw) code) -> (QqStep t))
  (many QqEnter : (erased (Pos) pos) (many (Raw) pr) (many (List $ Raw) xs) -> (QqStep (RawList pos xs))))

(def-fns _ $ (many qq-item : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (Raw) t) (many (Raw) after) ->
    (unique (MacroWorld) mw2 at mw) (many (QqStep t) r))
  (let ((unique mw1) (many part)) (qq-part mw t))
  (let-match many part (QqPlain)
    ((QqOne e) (values mw1 $ QqEmit t $ qq-cons here e after))
    ((QqSplice e) (values mw1 $ QqEmit t $ qq-call here (qq-h here _ _ _ (settled-of many raws-append)) $ Cons _ e $ Cons _ after $ Nil _)))
  (let ((unique mw2) (many pr)) (qq-pos mw1 here t))
  (let-match many t (RawList pos xs)
    ((RawWild _) (values mw2 $ QqEmit t $ qq-cons here (qq-call here (qq-h here _ _ _ (settled-of many RawWild)) $ Cons _ pr $ Nil _) after))
    ((RawSettled _ _ _ _ c) (values mw2 $ QqEmit t $ qq-cons here (qq-ref here pr _ _ _ c) after))
    ((RawSymbol p s)
      (let ((unique mw3) (many res)) (resolve mw2 s))
      (let ((unique mw4) (many c)) (match many res (((MacroWorld) w at mw) ((Raw) _))
        ((RSettled _ _ _ c) (values mw3 $ qq-ref here pr _ _ _ c))
        ((RHypothetical) (fail-raw mw3 p "a local name in a `qq` template; write it `(~ x)`"))
        ((RUnbound) (fail-raw mw3 p "an unbound name in a `qq` template"))))
      (values mw4 $ QqEmit t $ qq-cons here c after)))
  (values mw2 $ QqEnter pos pr xs))

(def-fns _ $ (many qq-go : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (subterm erased (Nat) fuel)
    (many (List $ Raw) ts) (many (Raw) after) (erased (Nat) a b) (erased (RawsSize ts a) p)
    (many (RawFrames (Pair (Raw) (Raw)) b) fr) (erased (Add a b fuel) s) ->
    (unique (MacroWorld) mw2 at mw) (many (Raw) code))
  (let-match many ts (Cons _ t rest)
    ((Nil _)
      (let-match many fr (RfPush _ rest2 ex a2 b2 _ p2 up s2) ((RfTop _) (values mw after)))
      (let-match many ex (MkPair _ _ pr after2))
      (let ((erased f) (erased u) (erased lt)) (raws-resume a b fuel a2 b2 p s s2))
      (tail $ qq-go mw here (subterm (lt-subterm f fuel lt)) f rest2
        (qq-cons here (qq-call here (qq-h here _ _ _ (settled-of many RawList)) $ Cons _ pr $ Cons _ after $ Nil _) after2)
        a2 b2 p2 up u)))
  (let ((unique mw1) (many step)) (qq-item mw here t after))
  (let-match many step (QqEnter pos pr xs)
    ((QqEmit _ code)
      (let ((erased ar) (erased f) (erased q) (erased u) (erased lt)) (raws-skip t rest a b fuel p s))
      (tail $ qq-go mw1 here (subterm (lt-subterm f fuel lt)) f rest code ar b q fr u)))
  (let ((erased m) (erased ar) (erased c) (erased f) (erased q) (erased r) (erased u) (erased v) (erased lt)) (raws-enter pos xs rest a b fuel p s))
  (let ((many rx) (erased prx)) (raws-rev-sized xs (Nil _) m (Zero) m q (RszNil) (add-zero-right m)))
  (tail $ qq-go mw1 here (subterm (lt-subterm f fuel lt)) f rx (qq-nil here) m c prx (RfPush _ rest (MkPair _ _ pr after) ar b c r fr u) v))

(def-fns _ $ (many qq-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (let ((many rx) (erased n) (erased p)) (raws-reverse args))
  (let ((unique mw1) (many code)) (qq-go mw here n rx (qq-nil here) n (Zero) p (RfTop _) (add-zero-right n)))
  (values mw1 $ Cons _ code $ Nil _))
(let ((many qq)) (MkMacro _ qq-fn))

(def-fns _ $ (many fresh-raw : (unique (MacroWorld) mw at vacant-slot) (many (Pos) p) (many (String) s) ->
    (unique (MacroWorld) mw2 at mw) (many (Raw) r))
  (let ((unique mw1) (many n) (erased g)) (gensym mw s))
  (values mw1 $ RawSymbol p $ SGen n s g))

(def-fns _ $ (many def-macro-shape : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (String) usage)
    (many (Raw) mname) (many (Raw) w) (many (Raw) p) (many (Raw) a) (many (List $ Raw) extra) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) params) (many (List $ Raw) rets) (many (List $ Raw) call))
  (let-match many extra (Cons _ hn r1) ((Nil _) (values mw (Nil _) (Nil _) (qq (values (~ w) $ (~ mname) (~ a))))))
  (let-match many r1 (Cons _ mn r2) ((Nil _) (values mw (qq (many (Pos) (~ hn))) (Nil _) (qq (values (~ w) $ (~ mname) (~ a) (~ p))))))
  (let-match many r2 (Nil _) ((Cons _ _ _) (let ((unique mw1) (many f)) (macro-fail mw here usage)) (values mw1 (Nil _) (Nil _) f)))
  (values mw (qq (many (Pos) (~ hn)) (unique (MacroWorld) (~ mn) at vacant-slot)) (qq (unique (MacroWorld) _ at (~ mn))) (qq ((~ mname) (~ a) (~ p) (~ w)))))

(def-fns _ $ (many def-macro-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (let ((many usage)) "`def-macro` takes a header `(name args [here [mw]])` and a body")
  (let-match many args (Cons _ header body) ((Nil _) (macro-fail mw here usage)))
  (let-match many header (RawList _ hs) (else (macro-fail mw here usage)))
  (let-match many hs (Cons _ mname r1) ((Nil _) (macro-fail mw here usage)))
  (let-match many r1 (Cons _ as extra) ((Nil _) (macro-fail mw here usage)))
  (let ((unique mw1) (many g)) (fresh-raw mw here "macro"))
  (let ((unique mw2) (many w)) (fresh-raw mw1 here "mw"))
  (let ((unique mw3) (many p)) (fresh-raw mw2 here "here"))
  (let ((unique mw4) (many a)) (fresh-raw mw3 here "args"))
  (let ((unique mw5) (many params) (many rets) (many call)) (def-macro-shape mw4 here usage mname w p a extra))
  (values mw5 $ qq
    (let ((many (~ mname)))
      (def-fns _ $ (many (~ mname) : (subterm many (List $ Raw) (~ as)) (~@ params) -> (~@ rets) (many (List $ Raw) _)) (~@ body))
      (def-fns _ $ (many (~ g) : (unique (MacroWorld) (~ w) at vacant-slot) (many (Pos) (~ p)) (many (List $ Raw) (~ a)) ->
          (unique (MacroWorld) _ at (~ w)) (many (List $ Raw) _))
        (~@ call))
      (MkMacro _ (~ g)))))
(let ((many def-macro)) (MkMacro _ def-macro-fn))

(def-fns _ $ (many and-fold : (subterm many (List $ Raw) rs) (many (List $ Raw) acc) -> (many (List $ Raw) r))
  (let-match many rs (Cons _ a rest) ((Nil _) acc))
  (tail $ and-fold rest (qq (match many (~ a) (((Bool) _)) ((BTrue) (~@ acc)) ((BFalse) (BFalse))))))

(def-fns _ $ (many or-fold : (subterm many (List $ Raw) rs) (many (List $ Raw) acc) -> (many (List $ Raw) r))
  (let-match many rs (Cons _ a rest) ((Nil _) acc))
  (tail $ or-fold rest (qq (match many (~ a) (((Bool) _)) ((BTrue) (BTrue)) ((BFalse) (~@ acc))))))

(def-macro (and args)
  (let ((many rx) (erased _) (erased _)) (raws-reverse args))
  (let-match many rx (Cons _ last before) ((Nil _) (qq (BTrue))))
  (tail $ and-fold before $ Cons _ last $ Nil _))

(def-macro (or args)
  (let ((many rx) (erased _) (erased _)) (raws-reverse args))
  (let-match many rx (Cons _ last before) ((Nil _) (qq (BFalse))))
  (tail $ or-fold before $ Cons _ last $ Nil _))
