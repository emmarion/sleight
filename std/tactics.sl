(def-fns _ $ (many is-head : (unique (MacroWorld) mw at vacant-slot) (many (Raw) hd)
    (erased Type T) (erased T t) (many (Settled (MErased) T t) want) -> (unique (MacroWorld) mw2 at mw) (many (Bool) b))
  (let-match many hd (RawSymbol _ s) (else (values mw (BFalse))))
  (let ((unique mw1) (many res)) (resolve mw s))
  (let-match many res (RSettled _ _ _ h) (else (values mw1 (BFalse))))
  (let ((unique mw2) (many e)) (settled-eq _ _ _ _ _ _ mw1 (settled-erase _ _ _ h) want))
  (values mw2 $ match many e (((Bool) _)) ((ESome _ _) (BTrue)) ((ENone _) (BFalse))))

(def-adts $ (OrderHead : -> Type)
  enum
  (many HLt : -> (OrderHead))
  (many HLe : -> (OrderHead))
  (many HNe : -> (OrderHead))
  (many HFalse : -> (OrderHead))
  (many HAdd : -> (OrderHead))
  (many HDouble : -> (OrderHead))
  (many HOther : -> (OrderHead)))

(def-fns _ $ (many head-or : (unique (MacroWorld) mw at vacant-slot) (many (Raw) hd) (erased Type T) (erased T t) (many (Settled (MErased) T t) want)
    (many (OrderHead) k) (many (OrderHead) found) -> (unique (MacroWorld) mw2 at mw) (many (OrderHead) r))
  (let-match many found (HOther) (else (values mw found)))
  (let ((unique mw1) (many b)) (is-head mw hd _ _ want))
  (values mw1 $ match many b (((OrderHead) _)) ((BTrue) k) ((BFalse) found)))

(def-fns _ $ (many order-head : (unique (MacroWorld) mw at vacant-slot) (many (Raw) hd) -> (unique (MacroWorld) mw2 at mw) (many (OrderHead) k))
  (let ((unique mw1) (many k1)) (head-or mw hd _ _ (settled-of erased Lt) (HLt) (HOther)))
  (let ((unique mw2) (many k2)) (head-or mw1 hd _ _ (settled-of erased NatLe) (HLe) k1))
  (let ((unique mw3) (many k3)) (head-or mw2 hd _ _ (settled-of erased Ne) (HNe) k2))
  (let ((unique mw4) (many k4)) (head-or mw3 hd _ _ (settled-of erased False) (HFalse) k3))
  (let ((unique mw5) (many k5)) (head-or mw4 hd _ _ (settled-of erased Add) (HAdd) k4))
  (head-or mw5 hd _ _ (settled-of erased Double) (HDouble) k5))

(def-fns _ $ (many raw-at : (subterm many (List $ Raw) xs) (many (Nat) i) (many (Pos) p) -> (many (Raw) r))
  (let-match many xs (Cons _ x rest) ((Nil _) (RawWild p)))
  (let-match many i (Succ j) ((Zero) x))
  (tail $ raw-at rest j p))

(def-fns _ $ (many split-arrow-from : (subterm many (List $ Raw) xs) (many (Pos) p) (many (List $ Raw) acc) ->
    (many (List $ Raw) params) (many (List $ Raw) returns))
  (let-match many xs (Cons _ x rest) ((Nil _) (let ((many ps) (erased _)) (list-reverse _ acc)) (values ps (Nil _))))
  (let-match many (same-sym x (RawSymbol p (SName "->"))) (BFalse)
    ((BTrue) (let ((many ps) (erased _)) (list-reverse _ acc)) (values ps rest)))
  (tail $ split-arrow-from rest p (Cons _ x acc)))

(def-fns _ $ (many split-arrow : (subterm many (List $ Raw) xs) (many (Pos) p) -> (many (List $ Raw) params) (many (List $ Raw) returns))
  (tail $ split-arrow-from xs p (Nil _)))

(def-adts $ (Edge : -> Type)
  enum
  (many MkEdge : (many (Raw) from) (many (Nat) p) (many (Nat) q) (many (Raw) proof) (many (Raw) to) -> (Edge)))

(def-fns _ $ (many edge-count : (subterm many (List (Edge)) xs) -> (many (Nat) n))
  (let ((many n) (erased _)) (list-count _ xs))
  n)

(def-fns _ $ (many monus : (subterm many (Nat) a) (many (Nat) b) -> (many (Nat) r))
  (let-match many b (Succ b1) ((Zero) a))
  (let-match many a (Succ a1) ((Zero) (Zero)))
  (tail $ monus a1 b1))

(def-fns _ $ (many wilds : (subterm many (Nat) k) (many (Pos) p) (many (List $ Raw) rest) -> (many (List $ Raw) out))
  (match many k _ ((Zero) rest) ((Succ k1) (tail $ wilds k1 p $ Cons _ (RawWild p) rest))))

(def-fns _ $ (many lemma-app : (many (Pos) p) (erased Type T) (erased T t) (many (Settled (MErased) T t) h)
    (many (Nat) k) (many (List $ Raw) args) -> (many (Raw) r))
  (RawList p $ Cons _ (RawSettled p _ _ _ h) $ wilds k p args))

(def-fns _ $ (many steps : (subterm many (Nat) k) (erased Type T) (erased T t) (many (Settled (MErased) T t) h)
    (many (Raw) proof) (many (Pos) p) -> (many (Raw) r))
  (match many k _
    ((Zero) proof)
    ((Succ k1) (tail $ steps k1 _ _ h (lemma-app p _ _ h 2 $ Cons _ proof $ Nil _) p))))

(def-fns _ $ (many peel : (subterm many (Nat) pn) (many (Nat) qn) (many (Raw) proof) (many (Pos) p) ->
    (many (Nat) pn2) (many (Nat) qn2) (many (Raw) proof2))
  (let-match many pn (Succ p1) ((Zero) (values pn qn proof)))
  (let-match many qn (Succ q1) ((Zero) (values pn qn proof)))
  (tail $ peel p1 q1 (steps 1 _ _ (settled-of erased lt-pred) proof p) p))

(def-fns _ $ (many finish : (many (Edge) path) (many (Raw) z) (many (Nat) a) (many (Nat) b) (many (Pos) p) -> (many (Maybe (Raw)) proof))
  (let-match many path (MkEdge _ pn qn pr y))
  (let-match many (same-raw y z) (BTrue) ((BFalse) (None _)))
  (let-match many (monus (nat-add qn a) (nat-add b pn)) (Zero) (else (None _)))
  (let ((many p1) (many q1) (many pr1)) (peel pn qn pr p))
  (let ((many up)) (monus a p1))
  (Some _ $ steps (monus b (nat-add q1 up)) _ _ (settled-of erased lt-weaken)
    (steps (monus p1 a) _ _ (settled-of erased lt-succ-left) (steps up _ _ (settled-of erased LtS) pr1 p) p) p))

(def-fns _ $ (many seen-raw : (many (Raw) x) (subterm many (List $ Raw) xs) -> (many (Bool) b))
  (let-match many xs (Cons _ y rest) ((Nil _) (BFalse)))
  (let-match many (same-raw x y) (BFalse) ((BTrue) (BTrue)))
  (tail $ seen-raw x rest))

(def-fns _ $ (many extend : (many (Edge) path) (many (Edge) e) (many (List $ Raw) seen) (many (Pos) p) -> (many (Maybe (Edge)) out))
  (let-match many path (MkEdge x pn qn pr y))
  (let-match many e (MkEdge u r t h v))
  (let-match many (same-raw u y) (BTrue) ((BFalse) (None _)))
  (let-match many (seen-raw v seen) (BFalse) ((BTrue) (None _)))
  (Some _ $ MkEdge x (Succ $ nat-add pn r) (nat-add qn t)
    (lemma-app p _ _ (settled-of erased lt-le-trans) 3 $
      Cons _ (steps (Succ r) _ _ (settled-of erased LtS) pr p) $ Cons _ (steps (Succ qn) _ _ (settled-of erased LtS) h p) $ Nil _)
    v))

(def-adts $ (Search : -> Type)
  enum
  (many SEnd : -> (Search))
  (many SPop : (many (Search) k) -> (Search))
  (many SStep : (many (Search) c) (many (Search) k) -> (Search)))

(def-adts $ (SearchOf : ((List (Edge)) edges) ((Nat) fuel) ((List (Edge)) todo) ((Search) k) ((Search) w) -> Type)
  enum
  (many SoZero : (erased (List (Edge)) edges todo) (erased (Search) k) -> (SearchOf edges (Zero) todo k (SPop k)))
  (many SoNil : (erased (List (Edge)) edges) (erased (Nat) f1) (erased (Search) k) -> (SearchOf edges (Succ f1) (Nil (Edge)) k (SPop k)))
  (many SoCons : (erased (List (Edge)) edges) (erased (Nat) f1) (erased (Edge) e) (erased (List (Edge)) rest) (erased (Search) k c k2)
     (erased (SearchOf edges f1 edges k2 c) p) (erased (SearchOf edges (Succ f1) rest k k2) q)
     -> (SearchOf edges (Succ f1) (Cons (Edge) e rest) k (SStep c k2))))

(def-fns _ $ (erased search-of : (erased (List (Edge)) edges) (subterm erased (Nat) fuel) (subterm erased (List (Edge)) todo) (erased (Search) k) ->
    (erased (Search) w) (erased (SearchOf edges fuel todo k w) p))
  (let-match erased fuel (Succ f1) ((Zero) (values (SPop k) (SoZero edges todo k))))
  (let-match erased todo (Cons _ e rest) ((Nil _) (values (SPop k) (SoNil edges f1 k))))
  (let ((erased k2) (erased q)) (search-of edges fuel rest k))
  (let ((erased c) (erased p)) (search-of edges f1 edges k2))
  (values (SStep c k2) (SoCons edges f1 e rest k c k2 p q)))

(def-adts $ (ReachStep : ((List (Edge)) edges) ((Nat) fuel) ((List (Edge)) todo) ((Search) k) ((Search) w) -> Type)
  enum
  (many RsPop : (erased (List (Edge)) edges) (erased (Nat) fuel) (erased (List (Edge)) todo) (erased (Search) k) -> (ReachStep edges fuel todo k (SPop k)))
  (many RsTry : (erased (List (Edge)) edges) (many (Nat) f1) (many (Edge) e) (many (List (Edge)) rest) (erased (Search) k c k2)
     (erased (SearchOf edges f1 edges k2 c) p) (erased (SearchOf edges (Succ f1) rest k k2) q)
     -> (ReachStep edges (Succ f1) (Cons (Edge) e rest) k (SStep c k2))))

(def-fns _ $ (many reach-step : (many (Nat) fuel) (erased (List (Edge)) edges) (many (List (Edge)) todo) (erased (Search) k w)
    (erased (SearchOf edges fuel todo k w) so) -> (many (ReachStep edges fuel todo k w) s))
  (let-match many fuel (Succ f1) ((Zero) (let-match erased so (SoZero _ _ _)) (RsPop _ _ _ _)))
  (let-match many todo (Cons _ e rest) ((Nil _) (let-match erased so (SoNil _ _ _)) (RsPop _ _ _ _)))
  (let-match erased so (SoCons _ _ _ _ _ c k2 p q))
  (RsTry _ f1 e rest _ c k2 p q))

(def-adts $ (ReachFrames : ((List (Edge)) edges) ((Search) k) -> Type)
  enum
  (many ReachTop : (erased (List (Edge)) edges) -> (ReachFrames edges (SEnd)))
  (many ReachPush : (erased (List (Edge)) edges) (many (Nat) fuel) (many (List (Edge)) rest) (many (Edge) path) (many (List $ Raw) seen)
     (erased (Search) k k2) (erased (SearchOf edges fuel rest k k2) p) (many (ReachFrames edges k) up) -> (ReachFrames edges k2)))

(def-fns _ $ (many reach-go : (subterm erased (Search) w) (many (Nat) fuel) (many (List (Edge)) edges) (many (List (Edge)) todo)
    (many (Edge) path) (many (List $ Raw) seen) (many (Raw) z) (many (Nat) a) (many (Nat) b) (many (Pos) p)
    (erased (Search) k) (erased (SearchOf edges fuel todo k w) so) (many (ReachFrames edges k) fr) -> (many (Maybe (Raw)) proof))
  (let-match many (finish path z a b p) (None _) ((Some _ r) (Some _ r)))
  (let-match many (reach-step fuel _ todo _ _ so) (RsTry _ f1 e rest _ c k2 sc sk)
    ((RsPop _ _ _ _)
      (let-match many fr (ReachPush _ f r pa se k1 _ sr up) ((ReachTop _) (None _)))
      (tail $ reach-go k f edges r pa se z a b p k1 sr up)))
  (let-match many (extend path e seen p) (Some _ path2) ((None _) (tail $ reach-go k2 fuel edges rest path seen z a b p k sk fr)))
  (let-match many path2 (MkEdge _ _ _ _ v))
  (tail $ reach-go c f1 edges edges path2 (Cons _ v seen) z a b p k2 sc (ReachPush _ fuel rest path seen k k2 sk fr)))

(def-fns _ $ (many reach : (many (Nat) fuel) (many (List (Edge)) edges) (many (List (Edge)) todo)
    (many (Edge) path) (many (List $ Raw) seen) (many (Raw) z) (many (Nat) a) (many (Nat) b) (many (Pos) p) -> (many (Maybe (Raw)) proof))
  (let ((erased w) (erased so)) (search-of edges fuel todo (SEnd)))
  (tail $ reach-go w fuel edges todo path seen z a b p (SEnd) so (ReachTop _)))

(def-fns _ $ (many decompose-from : (unique (MacroWorld) mw at vacant-slot) (subterm many (Raw) t) (many (Nat) acc) -> (unique (MacroWorld) mw2 at mw) (many (Raw) base) (many (Nat) n))
  (let-match many t (RawList _ ts) (else (values mw t acc)))
  (let-match many ts (Cons _ hd t1) ((Nil _) (values mw t acc)))
  (let-match many t1 (Cons _ x t2) ((Nil _) (values mw t acc)))
  (let-match many t2 (Nil _) (else (values mw t acc)))
  (let ((unique mw1) (many s)) (is-head mw hd _ _ (settled-of erased Succ)))
  (let-match many s (BTrue) ((BFalse) (values mw1 t acc)))
  (tail $ decompose-from mw1 x (Succ acc)))

(def-fns _ $ (many decompose : (unique (MacroWorld) mw at vacant-slot) (subterm many (Raw) t) -> (unique (MacroWorld) mw2 at mw) (many (Raw) base) (many (Nat) n))
  (tail $ decompose-from mw t (Zero)))

(def-fns _ $ (many hyp-edges-onto : (many (OrderHead) k) (many (List $ Raw) xs) (subterm many (List $ Raw) rnames) (many (Pos) p)
    (many (List (Edge)) more) -> (many (List (Edge)) out))
  (let-match many rnames (Cons _ n rest) ((Nil _) more))
  (let ((many x) (many y) (many z)) (values (raw-at xs 0 p) (raw-at xs 1 p) (raw-at xs 2 p)))
  (tail $ hyp-edges-onto k xs rest p $ match many k _
    ((HLt) (Cons _ (MkEdge x 0 0 n y) more))
    ((HLe) (Cons _ (MkEdge x 0 1 (lemma-app p _ _ (settled-of erased le-lt) 2 $ Cons _ n $ Nil _) y) more))
    ((HAdd)
      (Cons _ (MkEdge x 0 1 (lemma-app p _ _ (settled-of erased add-le-left) 3 $ Cons _ n $ Nil _) z) $
        Cons _ (MkEdge y 0 1 (lemma-app p _ _ (settled-of erased add-le-right) 3 $ Cons _ n $ Nil _) z) more))
    ((HDouble) (Cons _ (MkEdge x 0 1 (lemma-app p _ _ (settled-of erased double-le) 2 $ Cons _ n $ Nil _) y) more))
    (else more)))

(def-fns _ $ (many hyp-edges : (many (OrderHead) k) (many (List $ Raw) xs) (subterm many (List $ Raw) names) (many (Pos) p)
    (many (List (Edge)) later) -> (many (List (Edge)) out))
  (let ((many rn) (erased _)) (list-reverse _ names))
  (tail $ hyp-edges-onto k xs rn p later))

(def-fns _ $ (many param-edges : (unique (MacroWorld) mw at vacant-slot) (many (Raw) prm) (many (Pos) p) (many (List (Edge)) later) ->
    (unique (MacroWorld) mw2 at mw) (many (List (Edge)) out))
  (let-match many prm (RawList _ items) (else (values mw later)))
  (let-match many items (Cons _ _ i1) ((Nil _) (values mw later)))
  (let-match many i1 (Cons _ ty names) ((Nil _) (values mw later)))
  (let-match many ty (RawList _ ts) (else (values mw later)))
  (let-match many ts (Cons _ hd xs) ((Nil _) (values mw later)))
  (let ((unique mw1) (many k)) (order-head mw hd))
  (values mw1 $ hyp-edges k xs names p later))

(def-fns _ $ (many order-edges-onto : (unique (MacroWorld) mw at vacant-slot) (subterm many (List $ Raw) rparams) (many (Pos) p)
    (many (List (Edge)) later) -> (unique (MacroWorld) mw2 at mw) (many (List (Edge)) out))
  (let-match many rparams (Cons _ prm rest) ((Nil _) (values mw later)))
  (let ((unique mw1) (many later2)) (param-edges mw prm p later))
  (tail $ order-edges-onto mw1 rest p later2))

(def-fns _ $ (many order-edges : (unique (MacroWorld) mw at vacant-slot) (subterm many (List $ Raw) params) (many (Pos) p) ->
    (unique (MacroWorld) mw2 at mw) (many (List (Edge)) out))
  (let ((many rp) (erased _)) (list-reverse _ params))
  (tail $ order-edges-onto mw rp p (Nil _)))

(def-fns _ $ (many norm-edges-onto : (unique (MacroWorld) mw at vacant-slot) (subterm many (List (Edge)) es) (many (List (Edge)) acc) ->
    (unique (MacroWorld) mw2 at mw) (many (List (Edge)) out))
  (let-match many es (Cons _ e rest) ((Nil _) (let ((many out) (erased _)) (list-reverse _ acc)) (values mw out)))
  (let-match many e (MkEdge x pn qn pr y))
  (let ((unique mw1) (many u) (many i)) (decompose mw x))
  (let ((unique mw2) (many v) (many j)) (decompose mw1 y))
  (tail $ norm-edges-onto mw2 rest (Cons _ (MkEdge u (nat-add pn i) (nat-add qn j) pr v) acc)))

(def-fns _ $ (many norm-edges : (unique (MacroWorld) mw at vacant-slot) (subterm many (List (Edge)) es) ->
    (unique (MacroWorld) mw2 at mw) (many (List (Edge)) out))
  (tail $ norm-edges-onto mw es (Nil _)))

(def-fns _ $ (many prove-lt : (many (List (Edge)) edges) (many (Raw) x) (many (Nat) a) (many (Raw) z) (many (Nat) b) (many (Pos) p) ->
    (many (Maybe (Raw)) proof))
  (reach (edge-count edges) edges edges (MkEdge x 0 1 (RawList p $ Cons _ (RawSettled p _ _ _ (settled-of erased lt-succ)) $ Cons _ x $ Nil _) x) (Cons _ x $ Nil _) z a b p))

(def-fns _ $ (many cycle : (many (List (Edge)) edges) (subterm many (List (Edge)) todo) (many (Pos) p) -> (many (Maybe (Raw)) proof))
  (let-match many todo (Cons _ e rest) ((Nil _) (None _)))
  (let-match many e (MkEdge u _ _ _ v))
  (let-match many (reach (edge-count edges) edges edges e (Cons _ v $ Nil _) u 0 0 p) (None _) ((Some _ r) (Some _ r)))
  (tail $ cycle edges rest p))

(def-fns _ $ (many lemma-map : (many (Pos) p) (erased Type T) (erased T t) (many (Settled (MErased) T t) h) (many (Nat) k)
    (many (Maybe (Raw)) proof) -> (many (Maybe (Raw)) r))
  (match many proof _ ((Some _ pr) (Some _ $ lemma-app p _ _ h k $ Cons _ pr $ Nil _)) ((None _) (None _))))

(def-fns _ $ (many goal-proof : (many (OrderHead) k) (many (List (Edge)) edges) (many (Raw) x) (many (Nat) a) (many (Raw) z) (many (Nat) b)
    (many (Pos) p) -> (many (Maybe (Raw)) proof))
  (let-match many k (HNe)
    ((HLt) (prove-lt edges x a z b p))
    ((HLe) (lemma-map p _ _ (settled-of erased MkNatLe) 2 $ prove-lt edges x a z (Succ b) p))
    ((HFalse) (lemma-map p _ _ (settled-of erased lt-irrefl) 1 $ cycle edges edges p))
    (else (None _)))
  (let-match many (lemma-map p _ _ (settled-of erased NeLt) 2 $ prove-lt edges x a z b p) (None _) ((Some _ pr) (Some _ pr)))
  (lemma-map p _ _ (settled-of erased NeGt) 2 $ prove-lt edges z b x a p))

(def-fns _ $ (many lt-lemma-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) args) ->
    (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
  (let-match many args (Cons _ header _) ((Nil _) (macro-fail mw here "lt-lemma: expected a signature")))
  (let-match many header (RawList _ hs) (else (macro-fail mw here "lt-lemma: expected a signature")))
  (let-match many hs (Cons _ _ h1) ((Nil _) (macro-fail mw here "lt-lemma: expected a signature")))
  (let-match many h1 (Cons _ _ h2) ((Nil _) (macro-fail mw here "lt-lemma: expected a signature")))
  (let-match many h2 (Cons _ _ h3) ((Nil _) (macro-fail mw here "lt-lemma: expected a signature")))
  (let ((many params) (many returns)) (split-arrow h3 here))
  (let-match many returns (Cons _ ret _) ((Nil _) (macro-fail mw here "lt-lemma: expected one return")))
  (let-match many ret (RawList _ ritems) (else (macro-fail mw here "lt-lemma: expected one return")))
  (let-match many ritems (Cons _ _ r1) ((Nil _) (macro-fail mw here "lt-lemma: expected one return")))
  (let-match many r1 (Cons _ wanted _) ((Nil _) (macro-fail mw here "lt-lemma: expected one return")))
  (let-match many wanted (RawList _ gs) (else (macro-fail mw here "lt-lemma: the goal is not a relation")))
  (let-match many gs (Cons _ rel g1) ((Nil _) (macro-fail mw here "lt-lemma: the goal is not a relation")))
  (let ((unique mw1) (many k)) (order-head mw rel))
  (let-match many (match many k (((Bool) _)) ((HAdd) (BFalse)) ((HDouble) (BFalse)) ((HOther) (BFalse)) (else (BTrue))) (BTrue)
    ((BFalse) (macro-fail mw1 here "lt-lemma: the goal's head is not the prelude's `Lt` or `False`, or std's `NatLe` or `Ne`")))
  (let ((unique mw2) (many raw)) (order-edges mw1 params here))
  (let ((unique mw3) (many edges)) (norm-edges mw2 raw))
  (let ((unique mw4) (many x) (many a)) (decompose mw3 (raw-at g1 0 here)))
  (let ((unique mw5) (many z) (many b)) (decompose mw4 (raw-at g1 1 here)))
  (let-match many (goal-proof k edges x a z b here) (Some _ body)
    ((None _) (macro-fail mw5 here "lt-lemma: no chain of hypotheses reaches the goal")))
  (values mw5 $ Cons _ (RawList here $ Cons _ (RawSettled here _ _ _ (settled-of many def-fns)) $ Cons _ (RawWild here) $ Cons _ (RawList here $ Cons _ header $ Cons _ body $ Nil _) $ Nil _) $ Nil _))
(let ((many lt-lemma)) (MkMacro _ lt-lemma-fn))
