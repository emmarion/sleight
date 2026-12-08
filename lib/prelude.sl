; The source prelude (DESIGN.md section 42), elaborated ahead of every program. Its extern-marked
; definitions are the models the FFI's implementations in ffi.ml stand in for.
;
; Neither compiler reads this file at run time: lib/dune embeds it into the reference as Prelude_source,
; and lib/embed.sl into slc as prelude-source, read when slc is compiled, so an edit here needs a rebuild
; of each. Both compilers also name some of its definitions in their
; own source -- the literal types, the driver's Program and Request, the lemmas unary and distinct expand to,
; and the externs lib/ffi.ml and lib/ffi_templates.txt implement -- so renaming one here means renaming it there too.

(def-adts $ (Nat : -> Type)
  enum extern
  (many Zero : -> (Nat))
  (many Succ : (many (Nat) pred) -> (Nat)))

(def-adts $ (False : -> Type)
  enum)

(def-adts
  ((Eq : (Type A) (A x) (A y) -> Type)
    enum
    (many Refl : (erased Type A) (erased A x) -> (Eq A x x))))

(def-fns _ $ (erased eq-trans : (erased Type A) (erased A x) (erased A y) (erased A z)
    (erased (Eq A x y) e) (erased (Eq A y z) f) -> (erased (Eq A x z) g))
  (let-match erased e (Refl _ _))
  (match erased f _ ((Refl _ _) (Refl A x))))

(def-fns _ $ (erased eq-cong-succ : (erased (Nat) x) (erased (Nat) y) (erased (Eq (Nat) x y) e) ->
    (erased (Eq (Nat) (Succ x) (Succ y)) f))
  (match erased e _ ((Refl _ _) (Refl (Nat) (Succ x)))))

(def-adts
  ((Add : ((Nat) a) ((Nat) b) ((Nat) c) -> Type)
    enum
    (many AddZero : (erased (Nat) b) -> (Add (Zero) b b))
    (many AddSucc : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (erased (Add a b c) q) -> (Add (Succ a) b (Succ c)))))

(def-adts
  ((Lt : ((Nat) a) ((Nat) b) -> Type)
    enum
    (many LtZ : (erased (Nat) b) -> (Lt (Zero) (Succ b)))
    (many LtS : (erased (Nat) a) (erased (Nat) b) (erased (Lt a b) p) -> (Lt (Succ a) (Succ b)))))

(def-adts
  ((Double : ((Nat) a) ((Nat) b) -> Type)
    enum
    (many D0 : -> (Double (Zero) (Zero)))
    (many DS : (erased (Nat) a) (erased (Nat) b) (erased (Double a b) d) -> (Double (Succ a) (Succ (Succ b))))))

(def-adts
  ((Pow2 : ((Nat) k) ((Nat) v) -> Type)
    enum
    (many P0 : -> (Pow2 (Zero) (Succ (Zero))))
    (many PS : (erased (Nat) k) (erased (Nat) v) (erased (Nat) w) (erased (Pow2 k v) p) (erased (Double v w) d)
       -> (Pow2 (Succ k) w))))

(def-adts
  ((Mod : ((Nat) s) ((Nat) c) ((Nat) r) -> Type)
    enum
    (many ModLt : (erased (Nat) s) (erased (Nat) c) (erased (Lt s c) p) -> (Mod s c s))
    (many ModSub : (erased (Nat) s1) (erased (Nat) c) (erased (Nat) s) (erased (Nat) r) (erased (Add c s1 s) a) (erased (Mod s1 c r) m)
       -> (Mod s c r))))

; Parametric in the carrier and its strict order, every field erased, so a value is only its tag and two
; instances differ by a coercion (section 33).
(def-adts
  ((Cmp : (Type T) ((TyCtor (T x) (T y) -> Type) R) (T a) (T b) -> Type)
    enum
    (many CLt : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b)
                (erased (R a b) p) -> (Cmp T R a b))
    (many CEq : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) -> (Cmp T R a a))
    (many CGt : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b)
                (erased (R b a) q) -> (Cmp T R a b))))

(def-adts
  ((Apart : (Type T) ((TyCtor (T x) (T y) -> Type) R) (T a) (T b) -> Type)
    enum
    (many ApLt : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b)
                 (erased (R a b) p) -> (Apart T R a b))
    (many ApGt : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b)
                 (erased (R b a) q) -> (Apart T R a b))))

(def-adts
  ((EqDec : (Type T) ((TyCtor (T x) (T y) -> Type) R) (T a) (T b) -> Type)
    enum
    (many Equal : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) -> (EqDec T R a a))
    (many Unequal : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b)
                    (erased (Apart T R a b) d) -> (EqDec T R a b))))

(def-adts
  ((Le : (Type T) ((TyCtor (T x) (T y) -> Type) R) (T a) (T b) -> Type)
    enum
    (many LeLt : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b)
                   (erased (R a b) p) -> (Le T R a b))
    (many LeEq : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) -> (Le T R a a))))

(def-adts
  ((Dec : (Type T) ((TyCtor (T x) (T y) -> Type) R) (T a) (T b) -> Type)
    enum
    (many Yes : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b)
                (erased (R a b) p) -> (Dec T R a b))
    (many No : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b)
               (erased (Le T R b a) q) -> (Dec T R a b))))

(def-fns _ $ (many cmp-eq : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a) (erased T b)
    (many (Cmp T R a b) c) -> (many (EqDec T R a b) e))
  (match many c _
    ((CLt _ _ _ _ p) (Unequal T R a b $ ApLt T R a b p))
    ((CEq _ _ _) (Equal T R a))
    ((CGt _ _ _ _ q) (Unequal T R a b $ ApGt T R a b q))))

(def-fns _ $ (erased add-zero-right : (subterm erased (Nat) a) -> (erased (Add a (Zero) a) p))
  (match erased a _
    ((Zero) (AddZero (Zero)))
    ((Succ a1) (AddSucc a1 (Zero) a1 (add-zero-right a1)))))

(def-fns _ $ (erased add-succ-right : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (subterm erased (Add a b c) p) ->
    (erased (Add a (Succ b) (Succ c)) q))
  (match erased p _
    ((AddZero _) (AddZero (Succ b)))
    ((AddSucc a1 _ c0 q0) (AddSucc a1 (Succ b) (Succ c0) (add-succ-right a1 b c0 q0)))))

(def-fns _ $ (erased add-succ-right-inv : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (subterm erased (Add a (Succ b) c) p) ->
    (erased (Nat) c1) (erased (Eq (Nat) c (Succ c1)) e) (erased (Add a b c1) q))
  (let-match erased p (AddSucc a1 _ c0 q0) ((AddZero _) (values b (Refl (Nat) c) (AddZero b))))
  (let ((erased c1) (erased e1) (erased q1)) (add-succ-right-inv a1 b c0 q0))
  (match erased e1 _
    ((Refl _ _) (values (Succ c1) (Refl (Nat) c) (AddSucc a1 b c1 q1)))))

(def-fns _ $ (erased add-diag-double : (subterm erased (Nat) a) (erased (Nat) b) (erased (Add a a b) p) -> (erased (Double a b) d))
  (let-match erased p (AddSucc a1 _ c0 q0) ((AddZero _) (D0)))
  (let ((erased c1) (erased e1) (erased q1)) (add-succ-right-inv a1 a1 c0 q0))
  (match erased e1 _
    ((Refl _ _) (DS a1 c1 (add-diag-double a1 c1 q1)))))

(def-fns _ $ (erased double-pos : (erased (Nat) v) (erased (Nat) w) (erased (Lt (Zero) v) q) (erased (Double v w) d) ->
    (erased (Lt (Zero) w) r))
  (let-match erased q (LtZ _) (absurd LtS))
  (match erased d _
    (absurd D0)
    ((DS _ b2 _) (LtZ (Succ b2)))))

(def-fns _ $ (erased absurd lt-asym : (erased (Nat) r) (erased (Nat) c) (subterm erased (Lt r c) p) (erased (Lt c (Succ r)) g) -> (erased (False) f))
  (match erased p _
    (absurd (LtZ _) (let-match erased g (LtS _ _ g1)) g1)
    (absurd (LtS a b p1) (let-match erased g (LtS _ _ g1)) (lt-asym a b p1 g1))))

(def-fns _ $ (erased mod-succ-lt : (erased (Nat) s) (erased (Nat) c) (erased (Nat) r) (subterm erased (Mod s c r) q) (erased (Lt (Succ r) c) lt) ->
    (erased (Mod (Succ s) c (Succ r)) q1))
  (match erased q _
    ((ModLt _ _ _) (ModLt (Succ s) c lt))
    ((ModSub s1 _ _ _ a m) (ModSub (Succ s1) c (Succ s) (Succ r) (add-succ-right c s1 s a) (mod-succ-lt s1 c r m lt)))))

(def-fns _ $ (erased mod-succ-wrap : (erased (Nat) s) (erased (Nat) r) (subterm erased (Mod s (Succ r) r) q) -> (erased (Mod (Succ s) (Succ r) (Zero)) q1))
  (match erased q _
    ((ModLt _ _ _) (ModSub (Zero) (Succ r) (Succ s) (Zero) (add-zero-right (Succ r)) (ModLt (Zero) (Succ r) (LtZ r))))
    ((ModSub s1 _ _ _ a m) (ModSub (Succ s1) (Succ r) (Succ s) (Zero) (add-succ-right (Succ r) s1 s a) (mod-succ-wrap s1 r m)))))

(def-adts
  ((Half : ((Nat) n) -> Type)
    enum extern
    (many HZ : -> (Half (Zero)))
    (many H1 : (many (Nat) m) (erased (Nat) d) (erased (Double m d) dd) -> (Half (Succ d)))
    (many H2 : (many (Nat) m) (erased (Nat) d) (erased (Double m d) dd) -> (Half (Succ (Succ d))))))

(def-fns _ $ (erased add-shift : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (subterm erased (Add a (Succ b) c) p) ->
    (erased (Add (Succ a) b c) q))
  (match erased p _
    ((AddZero _) (AddSucc (Zero) b b (AddZero b)))
    ((AddSucc a1 _ c1 p1) (AddSucc a b c1 (add-shift a1 b c1 p1)))))

(def-fns _ $ (erased add-unshift : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (erased (Add (Succ a) b c) p) ->
    (erased (Add a (Succ b) c) q))
  (let-match erased p (AddSucc _ _ c1 p1))
  (add-succ-right a b c1 p1))

(def-fns _ $ (erased add-lt-mono : (erased (Nat) a x y s t) (subterm erased (Add a x s) p) (erased (Add a y t) q) (erased (Lt x y) l) -> (erased (Lt s t) r))
  (match erased p _
    ((AddZero _) (let-match erased q (AddZero _)) l)
    ((AddSucc a1 _ s1 p1)
      (let-match erased q (AddSucc _ _ t1 q1))
      (LtS s1 t1 (add-lt-mono a1 x y s1 t1 p1 q1 l)))))

(def-fns _ $ (erased add-fn : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c1) (erased (Nat) c2)
    (subterm erased (Add a b c1) p) (erased (Add a b c2) q) -> (erased (Eq (Nat) c1 c2) e))
  (let-match erased p (AddSucc a1 _ d1 p1) ((AddZero _) (match erased q _ ((AddZero _) (Refl (Nat) c1)) (absurd AddSucc))))
  (let-match erased q (AddSucc _ _ d2 q1) (absurd AddZero))
  (match erased (add-fn a1 b d1 d2 p1 q1) _ ((Refl _ _) (Refl (Nat) c1))))

(def-fns _ $ (erased add-reassoc : (erased (Nat) a b c ab s)
    (subterm erased (Add a b ab) p) (erased (Add ab c s) q) -> (erased (Nat) bc) (erased (Add b c bc) r) (erased (Add a bc s) t))
  (let-match erased p (AddSucc a1 _ ab1 p1) ((AddZero _) (values s q (AddZero s))))
  (let-match erased q (AddSucc _ _ s1 q1))
  (let ((erased bc) (erased r) (erased t1)) (add-reassoc a1 b c ab1 s1 p1 q1))
  (values bc r (AddSucc a1 bc s1 t1)))

(def-fns _ $ (many halve-from : (subterm many (Nat) r) (erased (Nat) i) (erased (Nat) n) (erased (Add r i n) a) (many (Half i) h) ->
    (many (Half n) h2))
  (let-match many r (Succ r1) ((Zero) (let-match erased a (AddZero _)) h))
  (let ((many (Half (Succ i)) h1))
    (match many h _
      ((HZ) (H1 (Zero) (Zero) (D0)))
      ((H1 m d dd) (H2 m d dd))
      ((H2 m d dd) (H1 (Succ m) (Succ (Succ d)) (DS m d dd)))))
  (tail $ halve-from r1 (Succ i) n (add-unshift r1 i n a) h1))

(def-fns _ $ (many extern nat-halve : (subterm many (Nat) n) -> (many (Half n) h))
  (halve-from n (Zero) n (add-zero-right n) (HZ)))

(def-fns _ $ (many extern add : (subterm many (Nat) a) (many (Nat) b) -> (many (Nat) c) (erased (Add a b c) p))
  (let-match many a (Succ k) ((Zero) (values b (AddZero b))))
  (let ((many c) (erased q)) (tail $ add k (Succ b)))
  (values c (add-shift k b c q)))

(def-fns _ $ (erased lt-succ : (subterm erased (Nat) a) -> (erased (Lt a (Succ a)) p))
  (match erased a _
    ((Zero) (LtZ (Zero)))
    ((Succ a1) (LtS a1 (Succ a1) (lt-succ a1)))))

(def-fns _ $ (erased lt-weaken : (erased (Nat) x) (erased (Nat) y) (subterm erased (Lt x y) p) -> (erased (Lt x (Succ y)) q))
  (match erased p _
    ((LtZ b) (LtZ (Succ b)))
    ((LtS a b p1) (LtS a (Succ b) (lt-weaken a b p1)))))

(def-fns _ $ (erased le-lt-succ : (erased (Nat) a) (erased (Nat) b) (erased (Le (Nat) Lt a b) p) -> (erased (Lt a (Succ b)) q))
  (match erased p _
    ((LeLt _ _ _ _ r) (lt-weaken a b r))
    ((LeEq _ _ _) (lt-succ a))))

(def-adts $ (ZeroOrSucc : ((Nat) n) -> Type)
  enum
  (many IsZero : -> (ZeroOrSucc (Zero)))
  (many IsSucc : (erased (Nat) m) -> (ZeroOrSucc (Succ m))))

(def-fns _ $ (many extern nat-zero-dec : (many (Nat) n) -> (many (ZeroOrSucc n) z))
  (match many n _
    ((Zero) (IsZero))
    ((Succ m) (IsSucc m))))

(def-fns _ $ (many cmp-from : (subterm many (Nat) a) (many (Nat) b) (erased (Nat) k) (erased (Nat) a0) (erased (Nat) b0)
    (erased (Add k a a0) pa) (erased (Add k b b0) pb) -> (many (Cmp (Nat) Lt a0 b0) c))
  (let-match many a (Succ a1)
    ((Zero)
      (let-match many b (Succ b1) ((Zero) (let-match erased (add-fn k a a0 b0 pa pb) (Refl _ _)) (CEq (Nat) Lt a0)))
      (CLt (Nat) Lt a0 b0 (add-lt-mono k a b a0 b0 pa pb (LtZ b1)))))
  (let-match many b (Succ b1) ((Zero) (CGt (Nat) Lt a0 b0 (add-lt-mono k b a b0 a0 pb pa (LtZ a1)))))
  (tail $ cmp-from a1 b1 (Succ k) a0 b0 (add-shift k a1 a0 pa) (add-shift k b1 b0 pb)))

(def-fns _ $ (many extern nat-cmp : (subterm many (Nat) a) (many (Nat) b) -> (many (Cmp (Nat) Lt a b) c))
  (tail $ cmp-from a b (Zero) a b (AddZero a) (AddZero b)))

(def-fns _ $ (many extern nat-eq : (many (Nat) a) (many (Nat) b) -> (many (EqDec (Nat) Lt a b) e))
  (tail (cmp-eq (Nat) Lt a b (nat-cmp a b))))

(def-fns _ $ (erased absurd apart-irrefl : (erased (Nat) a) (erased (Apart (Nat) Lt a a) d) -> (erased (False) f))
  (match erased d _
    (absurd (ApLt _ _ _ _ p) (lt-asym a a p (lt-weaken a a p)))
    (absurd (ApGt _ _ _ _ q) (lt-asym a a q (lt-weaken a a q)))))

(def-adts
  ((Mul : ((Nat) a) ((Nat) b) ((Nat) c) -> Type)
    enum
    (many MulZero : (erased (Nat) b) -> (Mul (Zero) b (Zero)))
    (many MulSucc : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (erased (Nat) d) (erased (Mul a b c) m) (erased (Add c b d) p)
       -> (Mul (Succ a) b d))))

(def-fns _ $ (erased add-comm : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (subterm erased (Add a b c) p) -> (erased (Add b a c) q))
  (match erased p _
    ((AddZero _) (add-zero-right b))
    ((AddSucc a1 _ c1 p1) (add-succ-right b a1 c1 (add-comm a1 b c1 p1)))))

(def-fns _ $ (many mul-from : (subterm many (Nat) a) (many (Nat) b) (many (Nat) acc) (erased (Nat) x) (erased (Nat) a0)
    (erased (Mul x b acc) m) (erased (Add x a a0) pa) -> (many (Nat) c) (erased (Mul a0 b c) p))
  (let-match many a (Succ a1)
    ((Zero) (let-match erased (add-fn x a x a0 (add-zero-right x) pa) (Refl _ _)) (values acc m)))
  (let ((many d) (erased q)) (add acc b))
  (tail $ mul-from a1 b d (Succ x) a0 (MulSucc x b acc d m q) (add-shift x a1 a0 pa)))

(def-fns _ $ (many extern mul : (subterm many (Nat) a) (many (Nat) b) -> (many (Nat) c) (erased (Mul a b c) p))
  (tail $ mul-from a b (Zero) (Zero) a (MulZero b) (AddZero a)))

(def-fns _ $ (many extern sub : (many (Nat) a) (subterm many (Nat) b) (erased (Lt b (Succ a)) le) -> (many (Nat) c) (erased (Add b c a) p))
  (let-match many b (Succ b1) ((Zero) (values a (AddZero a))))
  (let-match many a (Succ a1) (absurd (Zero) (let-match erased le (LtS _ _ l1)) l1))
  (let ((erased le1)) (match erased le (((Lt b1 (Succ a1)) l)) (absurd LtZ) ((LtS _ _ l1) l1)))
  (let ((many c) (erased q)) (tail $ sub a1 b1 le1))
  (values c (AddSucc b1 c a1 q)))

(def-fns _ $ (many succ-div : (many (Nat) q) (many (Nat) r) (many (Nat) c) (erased (Nat) m) (erased (Nat) s)
    (erased (Mul q c m) mm) (erased (Add m r s) a) (erased (Lt r c) p) ->
    (many (Nat) q1) (many (Nat) r1) (erased (Nat) m1) (erased (Mul q1 c m1) mm1) (erased (Add m1 r1 (Succ s)) a1) (erased (Lt r1 c) p1))
  (match many (nat-cmp (Succ r) c) _
    ((CLt _ _ _ _ lt) (values q (Succ r) m mm (add-succ-right m r s a) lt))
    ((CEq _ _ _) (values (Succ q) (Zero) (Succ s) (MulSucc q c m (Succ s) mm (add-succ-right m r s a)) (add-zero-right (Succ s)) (LtZ r)))
    (absurd (CGt _ _ _ _ gt) (lt-asym r c p gt))))

(def-fns _ $ (many divmod-from : (subterm many (Nat) t) (erased (Nat) i) (erased (Nat) s) (erased (Add t i s) ti) (many (Nat) c)
    (many (Nat) q) (many (Nat) r) (erased (Nat) m) (erased (Mul q c m) mm) (erased (Add m r i) a) (erased (Lt r c) p) ->
    (many (Nat) q2) (many (Nat) r2) (erased (Nat) m2) (erased (Mul q2 c m2) mm2) (erased (Add m2 r2 s) a2) (erased (Lt r2 c) p2))
  (let-match many t (Succ t1) ((Zero) (let-match erased ti (AddZero _)) (values q r m mm a p)))
  (let ((many q1) (many r1) (erased m1) (erased mm1) (erased a1) (erased p1)) (succ-div q r c m i mm a p))
  (tail $ divmod-from t1 (Succ i) s (add-unshift t1 i s ti) c q1 r1 m1 mm1 a1 p1))

(def-fns _ $ (many extern divmod : (subterm many (Nat) s) (many (Nat) c) (erased (Lt (Zero) c) pos) ->
    (many (Nat) q) (many (Nat) r) (erased (Nat) m) (erased (Mul q c m) mm) (erased (Add m r s) a) (erased (Lt r c) p))
  (tail $ divmod-from s (Zero) s (add-zero-right s) c (Zero) (Zero) (Zero) (MulZero c) (AddZero (Zero)) pos))

(def-fns _ $ (many extern div : (many (Nat) s) (many (Nat) c) (erased (Lt (Zero) c) pos) ->
    (many (Nat) q) (erased (Nat) m) (erased (Nat) r) (erased (Mul q c m) mm) (erased (Add m r s) a) (erased (Lt r c) p))
  (let ((many q) (erased r) (erased m) (erased mm) (erased a) (erased p)) (divmod s c pos))
  (values q m r mm a p))

(def-fns _ $ (erased lt-trans : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (subterm erased (Lt a b) p) (erased (Lt b c) q) -> (erased (Lt a c) r))
  (match erased p _
    ((LtZ _) (match erased q _ ((LtS _ y _) (LtZ y))))
    ((LtS a1 b1 p1) (match erased q _ ((LtS _ y q1) (LtS a1 y (lt-trans a1 b1 y p1 q1)))))))

(def-fns _ $ (erased lt-le-trans : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (subterm erased (Lt a b) p) (erased (Lt b (Succ c)) q) -> (erased (Lt a c) r))
  (match erased p _
    ((LtZ _)
      (let-match erased q (LtS _ _ q1))
      (match erased q1 _ ((LtZ z) (LtZ z)) ((LtS _ y2 _) (LtZ y2))))
    ((LtS a1 b1 p1)
      (let-match erased q (LtS _ _ q1))
      (match erased q1 _
        (absurd (LtZ _) p1)
        ((LtS b2 c1 q2) (LtS a1 c1 (lt-le-trans a1 b1 c1 p1 (LtS b2 c1 q2))))))))

(def-fns _ $ (erased lt-subterm : (erased (Nat) a) (subterm erased (Nat) b) (erased (Lt a b) p) -> (erased (Subterm (Nat) a (Nat) b) s))
  (let-match erased b (Succ b1) (absurd (Zero) p))
  (match erased (nat-cmp a b1) _
    ((CLt _ _ _ _ q) (subterm-trans (lt-subterm a b1 q) (prove-subterm b1 b)))
    ((CEq _ _ _) (prove-subterm a b))
    (absurd (CGt _ _ _ _ g) (lt-asym b1 a g p))))

(def-fns _ $ (erased add-le-left : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (subterm erased (Add a b c) p) -> (erased (Lt a (Succ c)) q))
  (match erased p _
    ((AddZero _) (LtZ b))
    ((AddSucc a1 _ c1 p1) (LtS a1 (Succ c1) (add-le-left a1 b c1 p1)))))

(def-fns _ $ (erased add-lt-left : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (subterm erased (Add a b c) p) (erased (Lt (Succ (Zero)) b) two) -> (erased (Lt (Succ a) c) q))
  (match erased p _
    ((AddZero _) two)
    ((AddSucc a1 _ c1 p1) (LtS (Succ a1) c1 (add-lt-left a1 b c1 p1 two)))))

(def-fns _ $ (erased mul-lt : (erased (Nat) q) (erased (Nat) c) (erased (Nat) m) (subterm erased (Mul (Succ q) c m) mm) (erased (Lt (Succ (Zero)) c) two) -> (erased (Lt (Succ q) m) l))
  (let-match erased mm (MulSucc _ _ m0 _ mm0 p0))
  (let-match erased q (Zero)
    ((Succ q1) (lt-trans (Succ q) (Succ m0) m (LtS q m0 (mul-lt q1 c m0 mm0 two)) (add-lt-left m0 c m p0 two))))
  (let-match erased mm0 (MulZero _))
  (match erased p0 _ ((AddZero _) two)))

(def-fns _ $ (erased divmod-lt : (erased (Nat) s) (erased (Nat) c) (erased (Nat) q) (erased (Nat) r) (erased (Nat) m)
    (erased (Mul q c m) mm) (erased (Add m r (Succ s)) a) (erased (Lt (Succ (Zero)) c) two) -> (erased (Lt q (Succ s)) l))
  (match erased q _
    ((Zero) (LtZ s))
    ((Succ q1) (lt-le-trans q m (Succ s) (mul-lt q1 c m mm two) (add-le-left m r (Succ s) a)))))

(def-lvl nat-lvl)

(def-fns nat-lvl $ (many nat-add at add : (many (Nat) a) (many (Nat) b) -> (many (Nat) c))
  (let ((many c) (erased _)) (delegate (add a b)))
  c)

(def-fns nat-lvl $ (many nat-mul at mul : (many (Nat) a) (many (Nat) b) -> (many (Nat) c))
  (let ((many c) (erased _)) (delegate (mul a b)))
  c)

(def-fns nat-lvl $ (many double : (many (Nat) a) -> (many (Nat) b) (erased (Double a b) d))
  (let ((many b) (erased p)) (add a a))
  (values b (add-diag-double a b p)))

(def-fns nat-lvl $ (many extern lt-dec : (many (Nat) a) (many (Nat) b) -> (many (Dec (Nat) Lt a b) d))
  (match many (nat-cmp a b) _
    ((CLt _ _ _ _ p) (Yes (Nat) Lt a b p))
    ((CEq _ _ _) (No (Nat) Lt a a (LeEq (Nat) Lt a)))
    ((CGt _ _ _ _ q) (No (Nat) Lt a b (LeLt (Nat) Lt b a q)))))

(def-fns _ $ (many succ-mod : (many (Nat) r) (many (Nat) c) (erased (Nat) s) (erased (Lt r c) p) (erased (Mod s c r) q) ->
    (many (Nat) r1) (erased (Lt r1 c) p1) (erased (Mod (Succ s) c r1) q1))
  (match many (nat-cmp (Succ r) c) _
    ((CLt _ _ _ _ lt) (values (Succ r) lt (mod-succ-lt s c r q lt)))
    ((CEq _ _ _) (values (Zero) (LtZ r) (mod-succ-wrap s r q)))
    (absurd (CGt _ _ _ _ gt) (lt-asym r c p gt))))

(def-fns _ $ (many mod-from : (subterm many (Nat) t) (erased (Nat) i) (erased (Nat) s) (erased (Add t i s) ti) (many (Nat) c)
    (many (Nat) r) (erased (Lt r c) p) (erased (Mod i c r) q) -> (many (Nat) r2) (erased (Lt r2 c) p2) (erased (Mod s c r2) q2))
  (let-match many t (Succ t1) ((Zero) (let-match erased ti (AddZero _)) (values r p q)))
  (let ((many r1) (erased p1) (erased q1)) (succ-mod r c i p q))
  (tail $ mod-from t1 (Succ i) s (add-unshift t1 i s ti) c r1 p1 q1))

(def-fns _ $ (many extern nat-mod : (subterm many (Nat) s) (many (Nat) c) (erased (Lt (Zero) c) pos) ->
    (many (Nat) r) (erased (Lt r c) p) (erased (Mod s c r) q))
  (tail $ mod-from s (Zero) s (add-zero-right s) c (Zero) pos (ModLt (Zero) c pos)))

(def-fns _ $ (many pow2-from : (subterm many (Nat) t) (erased (Nat) i) (erased (Nat) k) (erased (Add t i k) ti)
    (many (Nat) v) (erased (Pow2 i v) p) (erased (Lt (Zero) v) q) -> (many (Nat) v2) (erased (Pow2 k v2) p2) (erased (Lt (Zero) v2) q2))
  (let-match many t (Succ t1) ((Zero) (let-match erased ti (AddZero _)) (values v p q)))
  (let ((many w) (erased d)) (double v))
  (tail $ pow2-from t1 (Succ i) k (add-unshift t1 i k ti) w (PS i v w p d) (double-pos v w q d)))

(def-fns _ $ (many pow2 : (subterm many (Nat) k) -> (many (Nat) v) (erased (Pow2 k v) p) (erased (Lt (Zero) v) q))
  (tail $ pow2-from k (Zero) k (add-zero-right k) (Succ (Zero)) (P0) (LtZ (Zero))))

(let ((many eight)) (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Zero))))))))))
(let ((many u8-modulus) (erased u8-modulus-pow2) (erased u8-modulus-pos)) (pow2 eight))

(def-adts $ (U8 : -> Type)
  enum newtype
  (many MkU8 : (many (Nat) n) (erased (Lt n u8-modulus) p) -> (U8)))

(let ((erased sixty) (erased sixty-mul)) (mul (Succ (Succ (Succ (Succ (Succ (Succ (Zero))))))) (Succ (Succ eight))))
(let ((erased sixty-two) (erased sixty-two-add)) (add sixty (Succ (Succ (Zero)))))
(let ((erased u62-modulus) (erased u62-modulus-pow2) (erased u62-modulus-pos)) (pow2 sixty-two))

(def-adts $ (U62 : -> Type)
  enum newtype
  (many MkU62 : (many (Nat) n) (erased (Lt n u62-modulus) p) -> (U62)))

(def-fns _ $ (erased pow2-pos : (erased (Nat) k) (erased (Nat) v) (subterm erased (Pow2 k v) p) -> (erased (Lt (Zero) v) q))
  (match erased p _
    ((P0) (LtZ (Zero)))
    ((PS k1 v1 w p1 d) (double-pos v1 w (pow2-pos k1 v1 p1) d))))

(def-fns _ $ (erased double-mono : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (erased (Nat) d)
    (subterm erased (Lt a b) l) (erased (Double a c) p) (erased (Double b d) q) -> (erased (Lt c d) r))
  (match erased l _
    ((LtZ _)
      (let-match erased p (D0))
      (let-match erased q (DS _ d1 _))
      (LtZ (Succ d1)))
    ((LtS a1 b1 l1)
      (let-match erased p (DS _ c1 p1))
      (let-match erased q (DS _ d1 q1))
      (LtS (Succ c1) (Succ d1) (LtS c1 d1 (double-mono a1 b1 c1 d1 l1 p1 q1))))))

(def-fns _ $ (erased pow2-lt : (erased (Nat) k) (erased (Nat) k2) (erased (Nat) v) (erased (Nat) w)
    (subterm erased (Lt k k2) l) (erased (Pow2 k v) p) (erased (Pow2 k2 w) q) -> (erased (Lt v w) r))
  (match erased l _
    ((LtZ _)
      (let-match erased p (P0))
      (let-match erased q (PS _ _ _ q1 d))
      (let-match erased (pow2-pos _ _ q1) (LtZ _))
      (let-match erased d (DS _ y _))
      (LtS (Zero) (Succ y) (LtZ y)))
    ((LtS k1 k3 l1)
      (let-match erased p (PS _ v1 _ p1 dp))
      (let-match erased q (PS _ w1 _ q1 dq))
      (double-mono v1 w1 v w (pow2-lt k1 k3 v1 w1 l1 p1 q1) dp dq))))

(def-fns _ $ (erased eight-lt-sixty-two : -> (erased (Lt eight sixty-two) l))
  (let-match erased sixty-mul (MulSucc _ _ _ _ _ s60))
  (let ((erased ten-le)) (add-le-left _ _ _ (add-comm _ _ _ s60)))
  (let ((erased eight-ten)) (lt-trans eight (Succ eight) (Succ (Succ eight)) (lt-succ eight) (lt-succ (Succ eight))))
  (lt-le-trans eight sixty sixty-two (lt-le-trans _ _ _ eight-ten ten-le) (add-le-left _ _ _ sixty-two-add)))

(let ((erased u8-below-u62)) (pow2-lt _ _ _ _ (eight-lt-sixty-two) u8-modulus-pow2 u62-modulus-pow2))

(def-fns _ $ (erased mul-fn : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c1) (erased (Nat) c2)
    (subterm erased (Mul a b c1) p) (erased (Mul a b c2) q) -> (erased (Eq (Nat) c1 c2) e))
  (let-match erased p (MulSucc a1 _ x1 _ m1 p1)
    ((MulZero _) (match erased q _ ((MulZero _) (Refl (Nat) c1)) (absurd MulSucc))))
  (let-match erased q (MulSucc _ _ x2 _ m2 q1) (absurd MulZero))
  (match erased (mul-fn a1 b x1 x2 m1 m2) _
    ((Refl _ _) (add-fn x1 b c1 c2 p1 q1))))

(def-fns _ $ (erased add-pos-lt : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (subterm erased (Add a b c) p) (erased (Lt (Zero) b) pos) -> (erased (Lt a c) q))
  (match erased p _
    ((AddZero _) pos)
    ((AddSucc a1 _ c1 p1) (LtS a1 c1 (add-pos-lt a1 b c1 p1 pos)))))

(def-fns _ $ (erased mul-le : (erased (Nat) q) (erased (Nat) c) (erased (Nat) k) (subterm erased (Mul q c k) mm) (erased (Lt (Zero) c) pos) -> (erased (Lt q (Succ k)) l))
  (match erased mm _
    ((MulZero _) (LtZ k))
    ((MulSucc q1 _ k1 _ mm1 p1)
      (LtS q1 k (lt-le-trans q1 (Succ k1) k (mul-le q1 c k1 mm1 pos) (LtS k1 k (add-pos-lt k1 c k p1 pos)))))))

; Fast arithmetic: Nat is a bignum, but the u62 primitives take proofs that every value is below 2^62, so each runs as one machine operation instead of bignum code.
(def-fns _ $ (many extern u62-add : (many (Nat) n) (many (Nat) m)
    (erased (Nat) s) (erased (Add n m s) sum) (erased (Lt s u62-modulus) _ps) ->
    (many s is r))
  (let ((many s1) (erased sum1)) (add n m))
  (match erased (add-fn n m s1 s sum1 sum) _ ((Refl _ _) s1)))

(def-fns _ $ (many extern u62-sub : (many (Nat) n) (many (Nat) m)
    (erased (Lt n u62-modulus) pn) (erased (Lt m (Succ n)) le) ->
    (many (Nat) d) (erased (Add m d n) diff) (erased (Lt d u62-modulus) pd))
  (let ((many d) (erased diff)) (sub n m le))
  (values d diff (lt-le-trans d (Succ n) u62-modulus (add-le-left d m n (add-comm m d n diff)) (LtS n u62-modulus pn))))

(def-fns _ $ (many extern u62-mul : (many (Nat) n) (many (Nat) m)
    (erased (Lt n u62-modulus) _pn) (erased (Lt m u62-modulus) _pm)
    (erased (Nat) r) (erased (Mul n m r) prod) (erased (Lt r u62-modulus) _pr) ->
    (many r is c))
  (let ((many r1) (erased prod1)) (mul n m))
  (match erased (mul-fn n m r1 r prod1 prod) _ ((Refl _ _) r1)))

(def-fns _ $ (many extern u62-divmod : (many (Nat) n) (many (Nat) m)
    (erased (Lt n u62-modulus) pn) (erased (Lt m u62-modulus) pm) (erased (Lt (Zero) m) pos) ->
    (many (Nat) q) (many (Nat) r) (erased (Nat) k) (erased (Mul q m k) mm) (erased (Add k r n) ad) (erased (Lt r m) rlt)
    (erased (Lt q u62-modulus) pq) (erased (Lt r u62-modulus) pr))
  (let ((many q) (many r) (erased k) (erased mm) (erased ad) (erased rlt)) (divmod n m pos))
  (let ((erased qle)) (lt-le-trans q (Succ k) (Succ n) (mul-le q m k mm pos) (LtS k (Succ n) (add-le-left k r n ad))))
  (values q r k mm ad rlt (lt-le-trans q (Succ n) u62-modulus qle (LtS n u62-modulus pn)) (lt-trans r m u62-modulus rlt pm)))

(def-fns _ $ (many extern u62-div : (many (Nat) n) (many (Nat) m)
    (erased (Lt n u62-modulus) pn) (erased (Lt m u62-modulus) _pm) (erased (Lt (Zero) m) pos) ->
    (many (Nat) q) (erased (Nat) k) (erased (Nat) r) (erased (Mul q m k) mm) (erased (Add k r n) ad) (erased (Lt r m) rlt)
    (erased (Lt q u62-modulus) pq))
  (let ((many q) (erased k) (erased r) (erased mm) (erased ad) (erased rlt)) (div n m pos))
  (let ((erased qle)) (lt-le-trans q (Succ k) (Succ n) (mul-le q m k mm pos) (LtS k (Succ n) (add-le-left k r n ad))))
  (values q k r mm ad rlt (lt-le-trans q (Succ n) u62-modulus qle (LtS n u62-modulus pn))))

(def-fns _ $ (many extern u62-mod : (many (Nat) n) (many (Nat) m)
    (erased (Lt n u62-modulus) _pn) (erased (Lt m u62-modulus) pm) (erased (Lt (Zero) m) pos) ->
    (many (Nat) r) (erased (Lt r m) rlt) (erased (Mod n m r) md) (erased (Lt r u62-modulus) pr))
  (let ((many r) (erased rlt) (erased md)) (nat-mod n m pos))
  (values r rlt md (lt-trans r m u62-modulus rlt pm)))

(def-fns _ $ (many extern u62-cmp : (many (Nat) n) (many (Nat) m)
    (erased (Lt n u62-modulus) _pn) (erased (Lt m u62-modulus) _pm) ->
    (many (Cmp (Nat) Lt n m) c))
  (tail (nat-cmp n m)))

(def-fns _ $ (many extern u62-lt-dec : (many (Nat) n) (many (Nat) m)
    (erased (Lt n u62-modulus) _pn) (erased (Lt m u62-modulus) _pm) ->
    (many (Dec (Nat) Lt n m) d))
  (tail (lt-dec n m)))

(def-fns _ $ (many extern u62-eq : (many (Nat) n) (many (Nat) m)
    (erased (Lt n u62-modulus) _pn) (erased (Lt m u62-modulus) _pm) ->
    (many (EqDec (Nat) Lt n m) e))
  (tail (nat-eq n m)))

(def-adts $ (Bin : -> Type)
  enum
  (many BZ : -> (Bin))
  (many B1 : (many (Bin) rest) -> (Bin))
  (many B2 : (many (Bin) rest) -> (Bin)))

(def-adts
  ((Numeral : ((Bin) b) ((Nat) n) -> Type)
    enum
    (many NZ : -> (Numeral (BZ) (Zero)))
    (many N1 : (erased (Bin) b) (erased (Nat) m) (erased (Nat) d) (erased (Numeral b m) v) (erased (Double m d) dd)
       -> (Numeral (B1 b) (Succ d)))
    (many N2 : (erased (Bin) b) (erased (Nat) m) (erased (Nat) d) (erased (Numeral b m) v) (erased (Double m d) dd)
       -> (Numeral (B2 b) (Succ (Succ d))))))

(def-adts
  ((BinStack : ((Bin) b) ((Bin) b0) -> Type)
    enum
    (many BsTop : (erased (Bin) b0) -> (BinStack b0 b0))
    (many Bs1 : (erased (Bin) b) (erased (Bin) b0) (many (BinStack (B1 b) b0) rest) -> (BinStack b b0))
    (many Bs2 : (erased (Bin) b) (erased (Bin) b0) (many (BinStack (B2 b) b0) rest) -> (BinStack b b0))))

(def-fns _ $ (many bin-up : (erased (Bin) b) (erased (Bin) b0) (subterm many (BinStack b b0) s) (many (Nat) n) (erased (Numeral b n) v) ->
    (many (Nat) n0) (erased (Numeral b0 n0) v0))
  (let ((many d) (erased dd)) (double n))
  (match many s _
    ((BsTop _) (values n v))
    ((Bs1 _ _ rest) (tail $ bin-up (B1 b) b0 rest (Succ d) (N1 b n d v dd)))
    ((Bs2 _ _ rest) (tail $ bin-up (B2 b) b0 rest (Succ (Succ d)) (N2 b n d v dd)))))

(def-fns _ $ (many bin-down : (subterm many (Bin) b) (erased (Bin) b0) (many (BinStack b b0) s) -> (many (Nat) n0) (erased (Numeral b0 n0) v0))
  (match many b _
    ((BZ) (tail $ bin-up b b0 s (Zero) (NZ)))
    ((B1 b1) (tail $ bin-down b1 b0 (Bs1 b1 b0 s)))
    ((B2 b1) (tail $ bin-down b1 b0 (Bs2 b1 b0 s)))))

(def-fns _ $ (many bin-to-nat : (subterm many (Bin) b) -> (many (Nat) n) (erased (Numeral b n) v))
  (tail $ bin-down b b (BsTop b)))

; Reasoning about a numeral through its spelling rather than its opaque Nat: the relations below are
; functional and injective, and the spelling's successor is structural (DESIGN.md section 27's let-match
; carries their conclusions outward).

(def-fns _ $ (erased lt-unique :
    (erased (Nat) a) (erased (Nat) b) (subterm erased (Lt a b) p) (erased (Lt a b) q) ->
    (erased (Eq (Lt a b) p q) e))
  (let-match erased p (LtS a1 b1 p1) ((LtZ _) (match erased q _ ((LtZ _) (Refl (Lt a b) p)) (absurd LtS))))
  (let-match erased q (LtS _ _ q1) (absurd LtZ))
  (let ((erased ih)) (lt-unique a1 b1 p1 q1))
  (match erased ih _ ((Refl _ _) (Refl (Lt a b) p))))

(def-fns _ $ (erased double-fn :
    (erased (Nat) m) (erased (Nat) d1) (erased (Nat) d2)
    (subterm erased (Double m d1) p) (erased (Double m d2) q) -> (erased (Eq (Nat) d1 d2) e))
  (let-match erased p (DS a1 b1 pp) ((D0) (match erased q _ ((D0) (Refl (Nat) d1)) (absurd DS))))
  (let-match erased q (DS _ b2 qq) (absurd D0))
  (let ((erased ih)) (double-fn a1 b1 b2 pp qq))
  (match erased ih _ ((Refl _ _) (Refl (Nat) d1))))

(def-fns _ $ (erased pow2-fn : (erased (Nat) k) (erased (Nat) v) (erased (Nat) w)
    (subterm erased (Pow2 k v) p) (erased (Pow2 k w) q) -> (erased (Eq (Nat) v w) e))
  (let-match erased p (PS k1 v1 v2 p1 d1) ((P0) (match erased q _ ((P0) (Refl (Nat) (Succ (Zero)))) (absurd PS))))
  (let-match erased q (PS _ w1 w2 q1 d2)
    (absurd P0))
  (match erased (pow2-fn k1 v1 w1 p1 q1) _ ((Refl _ _) (double-fn v1 v2 w2 d1 d2))))

(def-fns _ $ (many sixty-two-many : -> (many sixty-two is k))
  (let ((many s) (erased ps)) (mul (Succ (Succ (Succ (Succ (Succ (Succ (Zero))))))) (Succ (Succ eight))))
  (let-match erased (mul-fn _ _ _ _ ps sixty-mul) (Refl _ _))
  (let ((many t) (erased pt)) (add s (Succ (Succ (Zero)))))
  (let-match erased (add-fn _ _ _ _ pt sixty-two-add) (Refl _ _))
  t)

(def-fns _ $ (many u62-modulus-many : -> (many u62-modulus is m))
  (let ((many v) (erased pv) (erased _)) (pow2 (sixty-two-many)))
  (let-match erased (pow2-fn _ _ _ pv u62-modulus-pow2) (Refl _ _))
  v)

(let ((many fifty-four) (erased _)) (mul (Succ (Succ (Succ (Succ (Succ (Succ (Zero))))))) (Succ eight)))
(let ((many fifty-seven) (erased _)) (add fifty-four (Succ (Succ (Succ (Zero))))))
(let ((erased array-limit) (erased array-limit-pow2) (erased _)) (pow2 fifty-four))
(let ((erased bytes-limit) (erased bytes-limit-pow2) (erased _)) (pow2 fifty-seven))
(comptime-match many (lt-dec fifty-four (sixty-two-many)) (Yes _ _ _ _ fifty-four-lt))
(comptime-match many (lt-dec fifty-seven (sixty-two-many)) (Yes _ _ _ _ fifty-seven-lt))
(let ((erased array-limit-below-u62)) (pow2-lt _ _ _ _ fifty-four-lt array-limit-pow2 u62-modulus-pow2))
(let ((erased bytes-limit-below-u62)) (pow2-lt _ _ _ _ fifty-seven-lt bytes-limit-pow2 u62-modulus-pow2))

(def-fns _ $ (erased lt-double-succ : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (erased (Nat) d)
    (subterm erased (Lt a b) l) (erased (Double a c) p) (erased (Double b d) q) -> (erased (Lt (Succ c) d) r))
  (match erased l _
    ((LtZ _)
      (let-match erased p (D0))
      (let-match erased q (DS _ d1 _))
      (LtS (Zero) (Succ d1) (LtZ d1)))
    ((LtS a1 b1 l1)
      (let-match erased p (DS _ c1 p1))
      (let-match erased q (DS _ d1 q1))
      (LtS (Succ (Succ c1)) (Succ d1) (LtS (Succ c1) d1 (lt-double-succ a1 b1 c1 d1 l1 p1 q1))))))

(def-fns _ $ (erased le-double : (erased (Nat) a) (erased (Nat) b) (erased (Nat) c) (erased (Nat) d)
    (erased (Le (Nat) Lt a b) l) (erased (Double a c) p) (erased (Double b d) q) -> (erased (Le (Nat) Lt c d) r))
  (let-match erased l (LeEq _ _ _) ((LeLt _ _ _ _ l1) (LeLt (Nat) Lt c d (double-mono a b c d l1 p q))))
  (let-match erased (double-fn a c d p q) (Refl _ _))
  (LeEq (Nat) Lt c))

(def-adts
  ((HalvedLt : ((Nat) n) ((Nat) v) ((Nat) n0) ((Nat) v0) -> Type)
    enum
    (many HlTop : (erased (Nat) n0) (erased (Nat) v0) -> (HalvedLt n0 v0 n0 v0))
    (many Hl1 : (erased (Nat) m) (erased (Nat) d) (erased (Double m d) dd) (erased (Nat) v1) (erased (Nat) v) (erased (Double v1 v) dv)
       (erased (Nat) n0) (erased (Nat) v0) (erased (HalvedLt (Succ d) v n0 v0) h) -> (HalvedLt m v1 n0 v0))
    (many Hl2 : (erased (Nat) m) (erased (Nat) d) (erased (Double m d) dd) (erased (Nat) v1) (erased (Nat) v) (erased (Double v1 v) dv)
       (erased (Nat) n0) (erased (Nat) v0) (erased (HalvedLt (Succ (Succ d)) v n0 v0) h) -> (HalvedLt (Succ m) v1 n0 v0))))

(def-fns _ $ (erased halved-lt : (erased (Nat) n) (erased (Nat) v) (erased (Nat) n0) (erased (Nat) v0)
    (subterm erased (HalvedLt n v n0 v0) h) (erased (Lt n v) l) -> (erased (Lt n0 v0) l0))
  (match erased h _
    ((HlTop _ _) l)
    ((Hl1 m d dd v1 v2 dv _ _ h1) (halved-lt (Succ d) v2 n0 v0 h1 (lt-double-succ m v1 d v2 l dd dv)))
    ((Hl2 m d dd v1 v2 dv _ _ h1) (halved-lt (Succ (Succ d)) v2 n0 v0 h1 (double-mono (Succ m) v1 (Succ (Succ d)) v2 l (DS m d dd) dv)))))

(def-fns _ $ (erased halved-le : (erased (Nat) n) (erased (Nat) v) (erased (Nat) n0) (erased (Nat) v0)
    (subterm erased (HalvedLt n v n0 v0) h) (erased (Le (Nat) Lt v n) l) -> (erased (Le (Nat) Lt v0 n0) l0))
  (match erased h _
    ((HlTop _ _) l)
    ((Hl1 m d dd v1 v2 dv _ _ h1)
      (halved-le (Succ d) v2 n0 v0 h1 (LeLt (Nat) Lt v2 (Succ d) (le-lt-succ v2 d (le-double v1 m v2 d l dv dd)))))
    ((Hl2 m d dd v1 v2 dv _ _ h1) (halved-le (Succ (Succ d)) v2 n0 v0 h1 (le-double v1 (Succ m) v2 (Succ (Succ d)) l dv (DS m d dd))))))

(def-fns _ $ (many lt-pow2-from : (many (Nat) n) (subterm many (Nat) k) (erased (Nat) v) (erased (Pow2 k v) p)
    (erased (Nat) n0) (erased (Nat) v0) (erased (HalvedLt n v n0 v0) h) -> (many (Dec (Nat) Lt n0 v0) d))
  (let-match many k (Succ k1)
    ((Zero)
      (let-match erased p (P0) (absurd PS))
      (match many (lt-dec n (Succ (Zero))) _
        ((Yes _ _ _ _ l) (Yes (Nat) Lt n0 v0 (halved-lt n v n0 v0 h l)))
        ((No _ _ _ _ q) (No (Nat) Lt n0 v0 (halved-le n v n0 v0 h q))))))
  (let-match erased p (PS _ v1 _ p1 dv) (absurd P0))
  (match many (nat-halve n) _
    ((HZ) (Yes (Nat) Lt n0 v0 (halved-lt n v n0 v0 h (pow2-pos _ _ p))))
    ((H1 m d dd) (tail $ lt-pow2-from m k1 v1 p1 n0 v0 (Hl1 m d dd v1 v dv n0 v0 h)))
    ((H2 m d dd) (tail $ lt-pow2-from (Succ m) k1 v1 p1 n0 v0 (Hl2 m d dd v1 v dv n0 v0 h)))))

(def-fns _ $ (many lt-pow2-dec : (many (Nat) n) (subterm many (Nat) k) (erased (Nat) v) (erased (Pow2 k v) p) ->
    (many (Dec (Nat) Lt n v) d))
  (tail $ lt-pow2-from n k v p n v (HlTop n v)))

(def-fns _ $ (many extern nat-fits-u62 : (many (Nat) n) -> (many (Dec (Nat) Lt n u62-modulus) d))
  (tail (lt-pow2-dec n (sixty-two-many) u62-modulus u62-modulus-pow2)))

(def-fns _ $ (many extern shl : (many (Nat) n) (many (Nat) k) ->
    (many (Nat) r) (erased (Nat) v) (erased (Pow2 k v) pk) (erased (Mul n v r) p))
  (let ((many v) (erased pk) (erased _)) (pow2 k))
  (let ((many r) (erased p)) (mul n v))
  (values r v pk p))

(def-fns _ $ (many extern shr : (many (Nat) n) (many (Nat) k) ->
    (many (Nat) q) (erased (Nat) v) (erased (Pow2 k v) pk)
    (erased (Nat) m) (erased (Nat) r) (erased (Mul q v m) mm) (erased (Add m r n) a) (erased (Lt r v) p))
  (let ((many v) (erased pk) (erased pos)) (pow2 k))
  (let ((many q) (erased m) (erased r) (erased mm) (erased a) (erased p)) (div n v pos))
  (values q v pk m r mm a p))

(def-fns _ $ (many nat-shl at shl : (many (Nat) n) (many (Nat) k) -> (many (Nat) r))
  (let ((many r) (erased _) (erased _) (erased _)) (delegate (shl n k)))
  r)

(def-fns _ $ (many nat-shr at shr : (many (Nat) n) (many (Nat) k) -> (many (Nat) q))
  (let ((many q) (erased _) (erased _) (erased _) (erased _) (erased _) (erased _) (erased _)) (delegate (shr n k)))
  q)

(def-fns _ $ (many extern u62-shl : (many (Nat) n) (many (Nat) k) (erased (Lt k (Succ sixty-two)) _pk)
    (erased (Nat) v) (erased (Pow2 k v) pv) (erased (Nat) r) (erased (Mul n v r) prod) (erased (Lt r u62-modulus) _pr) ->
    (many r is c))
  (let ((many r1) (erased v1) (erased pv1) (erased prod1)) (shl n k))
  (let-match erased (pow2-fn k v1 v pv1 pv) (Refl _ _))
  (match erased (mul-fn n v r1 r prod1 prod) _ ((Refl _ _) r1)))

(def-fns _ $ (many extern u62-shr : (many (Nat) n) (many (Nat) k)
    (erased (Lt n u62-modulus) pn) (erased (Lt k (Succ sixty-two)) _pk) ->
    (many (Nat) q) (erased (Nat) v) (erased (Pow2 k v) pv)
    (erased (Nat) m) (erased (Nat) r) (erased (Mul q v m) mm) (erased (Add m r n) a) (erased (Lt r v) rlt)
    (erased (Lt q u62-modulus) pq))
  (let ((many q) (erased v) (erased pv) (erased m) (erased r) (erased mm) (erased a) (erased rlt)) (shr n k))
  (let ((erased qle)) (lt-le-trans q (Succ m) (Succ n) (mul-le q v m mm (pow2-pos k v pv)) (LtS m (Succ n) (add-le-left m r n a))))
  (values q v pv m r mm a rlt (lt-le-trans q (Succ n) u62-modulus qle (LtS n u62-modulus pn))))

(def-adts $ (Bit : -> Type)
  enum
  (many Bit0 : -> (Bit))
  (many Bit1 : -> (Bit)))

(def-adts $ (BitOp : -> Type)
  enum
  (many MkBitOp : (many (Bit) f01) (many (Bit) f10) (many (Bit) f11) -> (BitOp)))

(def-adts
  ((BitApply : ((BitOp) t) ((Bit) x) ((Bit) y) ((Bit) z) -> Type)
    enum
    (many Ap00 : (erased (BitOp) t) -> (BitApply t (Bit0) (Bit0) (Bit0)))
    (many Ap01 : (erased (Bit) f01) (erased (Bit) f10) (erased (Bit) f11) -> (BitApply (MkBitOp f01 f10 f11) (Bit0) (Bit1) f01))
    (many Ap10 : (erased (Bit) f01) (erased (Bit) f10) (erased (Bit) f11) -> (BitApply (MkBitOp f01 f10 f11) (Bit1) (Bit0) f10))
    (many Ap11 : (erased (Bit) f01) (erased (Bit) f10) (erased (Bit) f11) -> (BitApply (MkBitOp f01 f10 f11) (Bit1) (Bit1) f11)))
  ((BitCons : ((Nat) m) ((Bit) x) ((Nat) n) -> Type)
    enum
    (many BC0 : (erased (Nat) m) (erased (Nat) d) (erased (Double m d) dd) -> (BitCons m (Bit0) d))
    (many BC1 : (erased (Nat) m) (erased (Nat) d) (erased (Double m d) dd) -> (BitCons m (Bit1) (Succ d))))
  ((Bitwise : ((BitOp) t) ((Nat) a) ((Nat) b) ((Nat) c) -> Type)
    enum
    (many BwZero : (erased (BitOp) t) -> (Bitwise t (Zero) (Zero) (Zero)))
    (many BwBit : (erased (BitOp) t) (erased (Nat) a) (erased (Nat) b) (erased (Nat) c)
       (erased (Bit) x) (erased (Bit) y) (erased (Bit) z) (erased (Nat) a2) (erased (Nat) b2) (erased (Nat) c2)
       (erased (Bitwise t a b c) p) (erased (BitApply t x y z) e)
       (erased (BitCons a x a2) pa) (erased (BitCons b y b2) pb) (erased (BitCons c z c2) pc)
       -> (Bitwise t a2 b2 c2))))


(let ((many and-op)) (MkBitOp (Bit0) (Bit0) (Bit1)))
(let ((many or-op)) (MkBitOp (Bit1) (Bit1) (Bit1)))
(let ((many xor-op)) (MkBitOp (Bit1) (Bit1) (Bit0)))

(def-fns _ $ (erased double-lt : (erased (Nat) m) (erased (Nat) d) (subterm erased (Double m d) dd) -> (erased (Lt m (Succ d)) l))
  (match erased dd _
    ((D0) (LtZ (Zero)))
    ((DS a b d1) (LtS a (Succ (Succ b)) (lt-weaken a (Succ b) (double-lt a b d1))))))

(def-fns _ $ (erased bitcons-lt : (erased (Nat) m) (erased (Bit) x) (erased (Nat) n) (erased (BitCons m x n) p) (erased (Lt (Zero) n) pos) -> (erased (Lt m n) l))
  (let-match erased p (BC0 _ _ dd)
    ((BC1 _ d dd) (double-lt m d dd)))
  (match erased dd _
    (absurd (D0) pos)
    ((DS a b d1) (LtS a (Succ b) (double-lt a b d1)))))

(def-fns _ $ (many nat-bit : (many (Nat) n) -> (many (Nat) m) (many (Bit) x) (erased (BitCons m x n) p))
  (match many (nat-halve n) _
    ((HZ) (values (Zero) (Bit0) (BC0 (Zero) (Zero) (D0))))
    ((H1 m d dd) (values m (Bit1) (BC1 m d dd)))
    ((H2 m d dd) (values (Succ m) (Bit0) (BC0 (Succ m) (Succ (Succ d)) (DS m d dd))))))

(def-fns _ $ (many bit-snoc : (many (Nat) c) (many (Bit) z) -> (many (Nat) c2) (erased (BitCons c z c2) p))
  (let ((many d) (erased dd)) (double c))
  (match many z _
    ((Bit0) (values d (BC0 c d dd)))
    ((Bit1) (values (Succ d) (BC1 c d dd)))))

(def-fns _ $ (many bit-apply : (many (BitOp) t) (many (Bit) x) (many (Bit) y) -> (many (Bit) z) (erased (BitApply t x y z) e))
  (let-match many t (MkBitOp f01 f10 f11))
  (match many x _
    ((Bit0) (match many y _ ((Bit0) (values (Bit0) (Ap00 t))) ((Bit1) (values f01 (Ap01 f01 f10 f11)))))
    ((Bit1) (match many y _ ((Bit0) (values f10 (Ap10 f01 f10 f11))) ((Bit1) (values f11 (Ap11 f01 f10 f11)))))))

(def-adts
  ((BwStack : ((BitOp) t) ((Nat) a) ((Nat) b) ((Nat) ta) ((Nat) tb) -> Type)
    enum
    (many BwTop : (erased (BitOp) t) (erased (Nat) ta) (erased (Nat) tb) -> (BwStack t ta tb ta tb))
    (many BwFrame : (erased (BitOp) t) (erased (Nat) a1) (erased (Nat) b1) (erased (Nat) a) (erased (Nat) b) (erased (Nat) ta) (erased (Nat) tb)
       (erased (Bit) x) (erased (Bit) y) (many (Bit) z) (erased (BitApply t x y z) e) (erased (BitCons a1 x a) pa) (erased (BitCons b1 y b) pb)
       (many (BwStack t a b ta tb) rest) -> (BwStack t a1 b1 ta tb))))

(def-fns _ $ (many bitwise-up : (erased (BitOp) t) (erased (Nat) a) (erased (Nat) b) (erased (Nat) ta) (erased (Nat) tb)
    (subterm many (BwStack t a b ta tb) s) (many (Nat) c) (erased (Bitwise t a b c) p) -> (many (Nat) tc) (erased (Bitwise t ta tb tc) tp))
  (let-match many s (BwFrame _ _ _ a2 b2 _ _ x y z e pa pb rest) ((BwTop _ _ _) (values c p)))
  (let ((many c2) (erased pc)) (bit-snoc c z))
  (tail $ bitwise-up t a2 b2 ta tb rest c2 (BwBit t a b c x y z a2 b2 c2 p e pa pb pc)))

(def-fns _ $ (many bitwise-down : (many (BitOp) t) (subterm many (Nat) a) (subterm many (Nat) b) (erased (Nat) ta) (erased (Nat) tb)
    (many (BwStack t a b ta tb) s) -> (many (Nat) tc) (erased (Bitwise t ta tb tc) tp))
  (let ((many a1) (many x) (erased pa)) (nat-bit a))
  (let ((many b1) (many y) (erased pb)) (nat-bit b))
  (let ((many z) (erased e)) (bit-apply t x y))
  (match many a _
    ((Zero)
      (let-match many b (Succ b0) ((Zero) (tail $ bitwise-up t a b ta tb s (Zero) (BwZero t))))
      (let-match erased pa (BC0 _ _ da) (absurd BC1))
      (let-match erased da (D0) (absurd DS))
      (let ((erased sb)) (lt-subterm b1 b (bitcons-lt b1 y b pb (LtZ b0))))
      (tail $ bitwise-down t a1 (subterm sb) b1 ta tb (BwFrame t a1 b1 a b ta tb x y z e pa pb s)))
    ((Succ a0)
      (let ((erased sa)) (lt-subterm a1 a (bitcons-lt a1 x a pa (LtZ a0))))
      (tail $ bitwise-down t (subterm sa) a1 b1 ta tb (BwFrame t a1 b1 a b ta tb x y z e pa pb s)))))

(def-fns _ $ (many bitwise : (many (BitOp) t) (subterm many (Nat) a) (subterm many (Nat) b) -> (many (Nat) c) (erased (Bitwise t a b c) p))
  (tail $ bitwise-down t a b a b (BwTop t a b)))

(def-fns _ $ (many extern nat-and : (many (Nat) a) (many (Nat) b) -> (many (Nat) c) (erased (Bitwise and-op a b c) p))
  (tail (bitwise and-op a b)))

(def-fns _ $ (many extern nat-or : (many (Nat) a) (many (Nat) b) -> (many (Nat) c) (erased (Bitwise or-op a b c) p))
  (tail (bitwise or-op a b)))

(def-fns _ $ (many extern nat-xor : (many (Nat) a) (many (Nat) b) -> (many (Nat) c) (erased (Bitwise xor-op a b c) p))
  (tail (bitwise xor-op a b)))

(def-fns _ $ (many extern u62-and : (many (Nat) n) (many (Nat) m) (erased (Lt n u62-modulus) _pn) (erased (Lt m u62-modulus) _pm) ->
    (many (Nat) r) (erased (Bitwise and-op n m r) p))
  (tail (nat-and n m)))

(def-fns _ $ (many extern u62-or : (many (Nat) n) (many (Nat) m) (erased (Lt n u62-modulus) _pn) (erased (Lt m u62-modulus) _pm) ->
    (many (Nat) r) (erased (Bitwise or-op n m r) p))
  (tail (nat-or n m)))

(def-fns _ $ (many extern u62-xor : (many (Nat) n) (many (Nat) m) (erased (Lt n u62-modulus) _pn) (erased (Lt m u62-modulus) _pm) ->
    (many (Nat) r) (erased (Bitwise xor-op n m r) p))
  (tail (nat-xor n m)))

(def-fns _ $ (many extern u62-inc : (many (Nat) n) (erased (Lt (Succ n) u62-modulus) _p) ->
    (many (Succ n) is r))
  (Succ n))

(def-fns _ $ (many extern u62-dec : (erased (Nat) m) (many (Succ m) is n) (erased (Lt n u62-modulus) _pn) ->
    (many m is r))
  (let-match many n (Succ m1))
  m1)

(def-fns _ $ (erased double-inj :
    (erased (Nat) m1) (erased (Nat) m2) (erased (Nat) d)
    (subterm erased (Double m1 d) p) (erased (Double m2 d) q) -> (erased (Eq (Nat) m1 m2) e))
  (let-match erased p (DS a1 b1 pp) ((D0) (match erased q _ ((D0) (Refl (Nat) m1)) (absurd DS))))
  (let-match erased q (DS a2 _ qq) (absurd D0))
  (let ((erased ih)) (double-inj a1 a2 b1 pp qq))
  (match erased ih _ ((Refl _ _) (Refl (Nat) m1))))

(def-fns _ $ (erased absurd double-parity :
    (erased (Nat) a) (erased (Nat) b) (erased (Nat) e)
    (subterm erased (Double a (Succ e)) p) (erased (Double b e) q) -> (erased (False) f))
  (let-match erased p (DS a1 _ pp))
  (let-match erased q (DS a2 b2 qq))
  (double-parity a1 a2 b2 pp qq))

(def-fns _ $ (erased bitcons-fn : (erased (Nat) m1) (erased (Bit) x1) (erased (Nat) m2) (erased (Bit) x2) (erased (Nat) n)
    (erased (BitCons m1 x1 n) p) (erased (BitCons m2 x2 n) q) -> (erased (Eq (Nat) m1 m2) em) (erased (Eq (Bit) x1 x2) ex))
  (match erased p _
    ((BC0 _ d dd1)
      (let-match erased q (BC0 _ _ dd2) (absurd (BC1 _ d2 dd2) (double-parity m1 m2 d2 dd1 dd2)))
      (match erased (double-inj m1 m2 d dd1 dd2) _ ((Refl _ _) (values (Refl (Nat) m1) (Refl (Bit) x1)))))
    ((BC1 _ d dd1)
      (let-match erased q (BC1 _ _ dd2) (absurd (BC0 _ _ dd2) (double-parity m2 m1 d dd2 dd1)))
      (match erased (double-inj m1 m2 d dd1 dd2) _ ((Refl _ _) (values (Refl (Nat) m1) (Refl (Bit) x1)))))))

(def-adts
  ((BitLength : ((Nat) n) ((Nat) l) -> Type)
    enum
    (many BLZero : -> (BitLength (Zero) (Zero)))
    (many BLCons : (erased (Nat) m) (erased (Bit) x) (erased (Nat) n) (erased (Nat) l)
       (erased (BitCons m x n) c) (erased (Lt (Zero) n) pos) (erased (BitLength m l) p) -> (BitLength n (Succ l)))))

(def-adts
  ((BitAt : ((Nat) n) ((Nat) k) ((Bit) x) -> Type)
    enum
    (many BitAtZ : (erased (Nat) m) (erased (Bit) x) (erased (Nat) n) (erased (BitCons m x n) c) -> (BitAt n (Zero) x))
    (many BitAtS : (erased (Nat) m) (erased (Bit) y) (erased (Nat) n) (erased (Nat) k) (erased (Bit) x)
       (erased (BitCons m y n) c) (erased (BitAt m k x) p) -> (BitAt n (Succ k) x))))

(def-adts
  ((BitLengthTo : ((Nat) n) ((Nat) n0) ((Nat) j) -> Type)
    enum
    (many BltTop : (erased (Nat) n0) -> (BitLengthTo n0 n0 (Zero)))
    (many BltStep : (erased (Nat) m) (erased (Bit) x) (erased (Nat) n) (erased (Nat) n0) (erased (Nat) j)
       (erased (BitCons m x n) c) (erased (Lt (Zero) n) pos) (erased (BitLengthTo n n0 j) h) -> (BitLengthTo m n0 (Succ j)))))

(def-fns _ $ (erased bit-length-to : (erased (Nat) n) (erased (Nat) n0) (erased (Nat) j) (subterm erased (BitLengthTo n n0 j) h)
    (erased (Nat) l) (erased (BitLength n l) p) (erased (Nat) t) (erased (Add j l t) a) -> (erased (BitLength n0 t) p0))
  (let-match erased h (BltStep _ x n1 _ j1 c pos h1) ((BltTop _) (let-match erased a (AddZero _)) p))
  (bit-length-to n1 n0 j1 h1 (Succ l) (BLCons n x n1 l c pos p) t (add-unshift j1 l t a)))

(def-fns _ $ (many bit-length-from : (subterm many (Nat) n) (many (Nat) j) (erased (Nat) n0) (erased (BitLengthTo n n0 j) h) ->
    (many (Nat) l) (erased (BitLength n0 l) p))
  (let-match many n (Succ n1) ((Zero) (values j (bit-length-to n n0 j h (Zero) (BLZero) j (add-zero-right j)))))
  (let ((many m) (erased x) (erased c)) (nat-bit n))
  (let ((erased sm)) (lt-subterm m n (bitcons-lt m x n c (LtZ n1))))
  (tail $ bit-length-from (subterm sm) m (Succ j) n0 (BltStep m x n n0 j c (LtZ n1) h)))

(def-fns _ $ (many extern bit-length : (subterm many (Nat) n) -> (many (Nat) l) (erased (BitLength n l) p))
  (tail $ bit-length-from n (Zero) n (BltTop n)))

(def-fns _ $ (many extern bit-test : (many (Nat) n) (subterm many (Nat) k) -> (many (Bit) x) (erased (BitAt n k x) p))
  (let ((many m) (many y) (erased c)) (nat-bit n))
  (let-match many k (Succ k1) ((Zero) (values y (BitAtZ m y n c))))
  (let ((many x) (erased p)) (tail $ bit-test m k1))
  (values x (BitAtS m y n k1 x c p)))

(def-fns _ $ (many nat-bit-length at bit-length : (many (Nat) n) -> (many (Nat) l))
  (let ((many l) (erased _)) (delegate (bit-length n)))
  l)

(def-fns _ $ (many nat-bit-test at bit-test : (many (Nat) n) (many (Nat) k) -> (many (Bit) x))
  (let ((many x) (erased _)) (delegate (bit-test n k)))
  x)

(def-fns _ $ (many extern u62-bit-length : (many (Nat) n) (erased (Lt n u62-modulus) _pn) ->
    (many (Nat) l) (erased (BitLength n l) p))
  (tail (bit-length n)))

(def-fns _ $ (many extern u62-bit-test : (many (Nat) n) (many (Nat) k)
    (erased (Lt n u62-modulus) _pn) (erased (Lt k (Succ sixty-two)) _pk) ->
    (many (Bit) x) (erased (BitAt n k x) p))
  (tail (bit-test n k)))

(def-fns _ $ (erased bit-length-fn : (erased (Nat) n) (erased (Nat) l1) (erased (Nat) l2)
    (subterm erased (BitLength n l1) p) (erased (BitLength n l2) q) -> (erased (Eq (Nat) l1 l2) e))
  (match erased p _
    ((BLZero) (match erased q _ ((BLZero) (Refl (Nat) l1)) (absurd (BLCons _ _ _ _ _ pos _) pos)))
    ((BLCons m1 x1 _ k1 c1 pos1 p1)
      (let-match erased q (BLCons m2 x2 _ k2 c2 _ q1) (absurd (BLZero) pos1))
      (let ((erased em) (erased _)) (bitcons-fn m1 x1 m2 x2 n c1 c2))
      (let-match erased em (Refl _ _))
      (match erased (bit-length-fn m1 k1 k2 p1 q1) _ ((Refl _ _) (Refl (Nat) l1))))))

(def-fns _ $ (erased bit-at-fn : (erased (Nat) n) (erased (Nat) k) (erased (Bit) x1) (erased (Bit) x2)
    (subterm erased (BitAt n k x1) p) (erased (BitAt n k x2) q) -> (erased (Eq (Bit) x1 x2) e))
  (match erased p _
    ((BitAtZ m1 _ _ c1)
      (let-match erased q (BitAtZ m2 _ _ c2))
      (let ((erased _) (erased ex)) (bitcons-fn m1 x1 m2 x2 n c1 c2))
      ex)
    ((BitAtS m1 y1 _ k1 _ c1 p1)
      (let-match erased q (BitAtS m2 y2 _ _ _ c2 q1))
      (let ((erased em) (erased _)) (bitcons-fn m1 y1 m2 y2 n c1 c2))
      (let-match erased em (Refl _ _))
      (bit-at-fn m1 k1 x1 x2 p1 q1))))

(def-adts
  ((PopCount : ((Nat) n) ((Nat) c) -> Type)
    enum
    (many PCZero : -> (PopCount (Zero) (Zero)))
    (many PCBit0 : (erased (Nat) m) (erased (Nat) n) (erased (Nat) c)
       (erased (BitCons m (Bit0) n) b) (erased (Lt (Zero) n) pos) (erased (PopCount m c) p) -> (PopCount n c))
    (many PCBit1 : (erased (Nat) m) (erased (Nat) n) (erased (Nat) c)
       (erased (BitCons m (Bit1) n) b) (erased (PopCount m c) p) -> (PopCount n (Succ c)))))

(def-adts
  ((TrailingZeros : ((Nat) n) ((Nat) k) -> Type)
    enum
    (many TZHere : (erased (Nat) m) (erased (Nat) n) (erased (BitCons m (Bit1) n) b) -> (TrailingZeros n (Zero)))
    (many TZThere : (erased (Nat) m) (erased (Nat) n) (erased (Nat) k)
       (erased (BitCons m (Bit0) n) b) (erased (TrailingZeros m k) p) -> (TrailingZeros n (Succ k)))))

(def-fns _ $ (erased half-pos : (erased (Nat) m) (erased (Nat) d) (erased (Double m d) dd) (erased (Lt (Zero) d) pos) -> (erased (Lt (Zero) m) l))
  (match erased dd _
    (absurd (D0) pos)
    ((DS a _ _) (LtZ a))))

(def-adts
  ((PopCountTo : ((Nat) n) ((Nat) n0) ((Nat) j) -> Type)
    enum
    (many PctTop : (erased (Nat) n0) -> (PopCountTo n0 n0 (Zero)))
    (many Pct0 : (erased (Nat) m) (erased (Nat) n) (erased (Nat) n0) (erased (Nat) j)
       (erased (BitCons m (Bit0) n) b) (erased (Lt (Zero) n) pos) (erased (PopCountTo n n0 j) h) -> (PopCountTo m n0 j))
    (many Pct1 : (erased (Nat) m) (erased (Nat) n) (erased (Nat) n0) (erased (Nat) j)
       (erased (BitCons m (Bit1) n) b) (erased (PopCountTo n n0 j) h) -> (PopCountTo m n0 (Succ j)))))

(def-fns _ $ (erased popcount-to : (erased (Nat) n) (erased (Nat) n0) (erased (Nat) j) (subterm erased (PopCountTo n n0 j) h)
    (erased (Nat) c) (erased (PopCount n c) p) (erased (Nat) t) (erased (Add j c t) a) -> (erased (PopCount n0 t) p0))
  (let-match erased h (PctTop _)
    ((Pct0 _ n1 _ _ b pos h1) (popcount-to n1 n0 j h1 c (PCBit0 n n1 c b pos p) t a))
    ((Pct1 _ n1 _ j1 b h1) (popcount-to n1 n0 j1 h1 (Succ c) (PCBit1 n n1 c b p) t (add-unshift j1 c t a))))
  (let-match erased a (AddZero _))
  p)

(def-fns _ $ (many popcount-from : (subterm many (Nat) n) (many (Nat) j) (erased (Nat) n0) (erased (PopCountTo n n0 j) h) ->
    (many (Nat) c) (erased (PopCount n0 c) p))
  (let-match many n (Succ n1) ((Zero) (values j (popcount-to n n0 j h (Zero) (PCZero) j (add-zero-right j)))))
  (let ((many m) (many x) (erased b)) (nat-bit n))
  (let ((erased sm)) (lt-subterm m n (bitcons-lt m x n b (LtZ n1))))
  (match many x _
    ((Bit0) (tail $ popcount-from (subterm sm) m j n0 (Pct0 m n n0 j b (LtZ n1) h)))
    ((Bit1) (tail $ popcount-from (subterm sm) m (Succ j) n0 (Pct1 m n n0 j b h)))))

(def-fns _ $ (many extern popcount : (subterm many (Nat) n) -> (many (Nat) c) (erased (PopCount n c) p))
  (tail $ popcount-from n (Zero) n (PctTop n)))

(def-adts
  ((TrailingZerosTo : ((Nat) n) ((Nat) n0) ((Nat) j) -> Type)
    enum
    (many TztTop : (erased (Nat) n0) -> (TrailingZerosTo n0 n0 (Zero)))
    (many TztStep : (erased (Nat) m) (erased (Nat) n) (erased (Nat) n0) (erased (Nat) j)
       (erased (BitCons m (Bit0) n) b) (erased (TrailingZerosTo n n0 j) h) -> (TrailingZerosTo m n0 (Succ j)))))

(def-fns _ $ (erased trailing-zeros-to : (erased (Nat) n) (erased (Nat) n0) (erased (Nat) j) (subterm erased (TrailingZerosTo n n0 j) h)
    (erased (Nat) k) (erased (TrailingZeros n k) p) (erased (Nat) t) (erased (Add j k t) a) -> (erased (TrailingZeros n0 t) p0))
  (let-match erased h (TztStep _ n1 _ j1 b h1) ((TztTop _) (let-match erased a (AddZero _)) p))
  (trailing-zeros-to n1 n0 j1 h1 (Succ k) (TZThere n n1 k b p) t (add-unshift j1 k t a)))

(def-fns _ $ (many trailing-zeros-from : (subterm many (Nat) n) (erased (Lt (Zero) n) pos) (many (Nat) j) (erased (Nat) n0)
    (erased (TrailingZerosTo n n0 j) h) -> (many (Nat) k) (erased (TrailingZeros n0 k) p))
  (let ((many m) (many x) (erased b)) (nat-bit n))
  (let-match many x (Bit0) ((Bit1) (values j (trailing-zeros-to n n0 j h (Zero) (TZHere m n b) j (add-zero-right j)))))
  (let-match erased b (BC0 _ _ dd) (absurd BC1))
  (let ((erased sm)) (lt-subterm m n (bitcons-lt m x n b pos)))
  (tail $ trailing-zeros-from (subterm sm) m (half-pos m n dd pos) (Succ j) n0 (TztStep m n n0 j b h)))

(def-fns _ $ (many extern trailing-zeros : (subterm many (Nat) n) (erased (Lt (Zero) n) pos) ->
    (many (Nat) k) (erased (TrailingZeros n k) p))
  (tail $ trailing-zeros-from n pos (Zero) n (TztTop n)))

(def-fns _ $ (many extern u62-popcount : (many (Nat) n) (erased (Lt n u62-modulus) _pn) ->
    (many (Nat) c) (erased (PopCount n c) p))
  (tail (popcount n)))

(def-fns _ $ (many extern u62-trailing-zeros : (many (Nat) n) (erased (Lt n u62-modulus) _pn) (erased (Lt (Zero) n) pos) ->
    (many (Nat) k) (erased (TrailingZeros n k) p))
  (tail (trailing-zeros n pos)))

(def-fns _ $ (erased popcount-fn : (erased (Nat) n) (erased (Nat) c1) (erased (Nat) c2)
    (subterm erased (PopCount n c1) p) (erased (PopCount n c2) q) -> (erased (Eq (Nat) c1 c2) e))
  (match erased p _
    ((PCZero) (match erased q _ ((PCZero) (Refl (Nat) c1)) (absurd (PCBit0 _ _ _ _ pos _) pos) (absurd (PCBit1 _ _ _ b _) b)))
    ((PCBit0 m1 _ k1 b1 pos1 p1)
      (match erased q _
        (absurd (PCZero) pos1)
        ((PCBit0 m2 _ k2 b2 _ q1)
          (let ((erased em) (erased _)) (bitcons-fn m1 (Bit0) m2 (Bit0) n b1 b2))
          (let-match erased em (Refl _ _))
          (popcount-fn m1 k1 k2 p1 q1))
        (absurd (PCBit1 m2 _ _ b2 _) (let ((erased _) (erased ex)) (bitcons-fn m1 (Bit0) m2 (Bit1) n b1 b2)) ex)))
    ((PCBit1 m1 _ k1 b1 p1)
      (match erased q _
        (absurd (PCZero) b1)
        (absurd (PCBit0 m2 _ _ b2 _ _) (let ((erased _) (erased ex)) (bitcons-fn m1 (Bit1) m2 (Bit0) n b1 b2)) ex)
        ((PCBit1 m2 _ k2 b2 q1)
          (let ((erased em) (erased _)) (bitcons-fn m1 (Bit1) m2 (Bit1) n b1 b2))
          (let-match erased em (Refl _ _))
          (match erased (popcount-fn m1 k1 k2 p1 q1) _ ((Refl _ _) (Refl (Nat) c1))))))))

(def-fns _ $ (erased trailing-zeros-fn : (erased (Nat) n) (erased (Nat) k1) (erased (Nat) k2)
    (subterm erased (TrailingZeros n k1) p) (erased (TrailingZeros n k2) q) -> (erased (Eq (Nat) k1 k2) e))
  (match erased p _
    ((TZHere m1 _ b1)
      (match erased q _
        ((TZHere _ _ _) (Refl (Nat) k1))
        (absurd (TZThere m2 _ _ b2 _) (let ((erased _) (erased ex)) (bitcons-fn m1 (Bit1) m2 (Bit0) n b1 b2)) ex)))
    ((TZThere m1 _ j1 b1 p1)
      (match erased q _
        (absurd (TZHere m2 _ b2) (let ((erased _) (erased ex)) (bitcons-fn m1 (Bit0) m2 (Bit1) n b1 b2)) ex)
        ((TZThere m2 _ j2 b2 q1)
          (let ((erased em) (erased _)) (bitcons-fn m1 (Bit0) m2 (Bit0) n b1 b2))
          (let-match erased em (Refl _ _))
          (match erased (trailing-zeros-fn m1 j1 j2 p1 q1) _ ((Refl _ _) (Refl (Nat) k1))))))))

(def-fns _ $ (erased numeral-zero :
    (erased (Nat) n) (erased (Numeral (BZ) n) v) -> (erased (Eq (Nat) n (Zero)) e))
  (match erased v _
    ((NZ) (Refl (Nat) n))
    (absurd N1)
    (absurd N2)))

(def-fns _ $ (erased numeral-fn :
    (erased (Bin) b) (erased (Nat) m1) (erased (Nat) m2)
    (subterm erased (Numeral b m1) v1) (erased (Numeral b m2) v2) -> (erased (Eq (Nat) m1 m2) e))
  (match erased v1 _
    ((NZ) (match erased v2 _ ((NZ) (Refl (Nat) m1)) (absurd N1) (absurd N2)))
    ((N1 c1 x1 d1 w1 dd1)
      (let-match erased v2 (N1 _ x2 d2 w2 dd2) (absurd NZ) (absurd N2))
      (let ((erased ih)) (numeral-fn c1 x1 x2 w1 w2))
      (let-match erased ih (Refl _ _))
      (let ((erased ed)) (double-fn x1 d1 d2 dd1 dd2))
      (match erased ed _ ((Refl _ _) (Refl (Nat) m1))))
    ((N2 c1 x1 d1 w1 dd1)
      (let-match erased v2 (N2 _ x2 d2 w2 dd2) (absurd NZ) (absurd N1))
      (let ((erased ih)) (numeral-fn c1 x1 x2 w1 w2))
      (let-match erased ih (Refl _ _))
      (let ((erased ed)) (double-fn x1 d1 d2 dd1 dd2))
      (match erased ed _ ((Refl _ _) (Refl (Nat) m1))))))

(def-fns _ $ (erased numeral-inj :
    (erased (Bin) b1) (erased (Bin) b2) (erased (Nat) n)
    (subterm erased (Numeral b1 n) v1) (erased (Numeral b2 n) v2) -> (erased (Eq (Bin) b1 b2) e))
  (match erased v1 _
    ((NZ) (match erased v2 _ ((NZ) (Refl (Bin) b1)) (absurd N1) (absurd N2)))
    ((N1 c1 m1 d1 w1 dd1)
      (let-match erased v2 (N1 c2 m2 _ w2 dd2) (absurd NZ) (absurd (N2 _ m2 d2 _ dd2) (double-parity m1 m2 d2 dd1 dd2)))
      (let ((erased em)) (double-inj m1 m2 d1 dd1 dd2))
      (let-match erased em (Refl _ _))
      (let ((erased ih)) (numeral-inj c1 c2 m1 w1 w2))
      (match erased ih _ ((Refl _ _) (Refl (Bin) b1))))
    ((N2 c1 m1 d1 w1 dd1)
      (let-match erased v2 (N2 c2 m2 _ w2 dd2) (absurd NZ) (absurd (N1 _ m2 _ _ dd2) (double-parity m2 m1 d1 dd2 dd1)))
      (let ((erased em)) (double-inj m1 m2 d1 dd1 dd2))
      (let-match erased em (Refl _ _))
      (let ((erased ih)) (numeral-inj c1 c2 m1 w1 w2))
      (match erased ih _ ((Refl _ _) (Refl (Bin) b1))))))

(def-adts
  ((BinSucc : ((Bin) b) ((Bin) c) -> Type)
    enum
    (many BSZ : -> (BinSucc (BZ) (B1 (BZ))))
    (many BS1 : (erased (Bin) b) -> (BinSucc (B1 b) (B2 b)))
    (many BS2 : (erased (Bin) b) (erased (Bin) c) (erased (BinSucc b c) s) -> (BinSucc (B2 b) (B1 c)))))

(def-fns _ $ (erased numeral-succ :
    (erased (Bin) b) (erased (Bin) c) (erased (Nat) m) (erased (Nat) n)
    (subterm erased (BinSucc b c) s)
    (erased (Numeral b m) v) (erased (Numeral c n) w) -> (erased (Eq (Nat) n (Succ m)) e))
  (match erased s _
    ((BSZ)
      (let-match erased v (NZ) (absurd N1) (absurd N2))
      (let-match erased w (N1 _ _ _ w1 dd1) (absurd NZ) (absurd N2))
      (let-match erased w1 (NZ)
        (absurd N1)
        (absurd N2))
      (match erased dd1 _ ((D0) (Refl (Nat) n)) (absurd DS)))
    ((BS1 _)
      (let-match erased v (N1 c1 x1 d1 w1 dd1) (absurd NZ) (absurd N2))
      (let-match erased w (N2 _ x2 d2 w2 dd2) (absurd NZ) (absurd N1))
      (let ((erased ex)) (numeral-fn c1 x1 x2 w1 w2))
      (let-match erased ex (Refl _ _))
      (let ((erased ed)) (double-fn x1 d1 d2 dd1 dd2))
      (match erased ed _ ((Refl _ _) (Refl (Nat) n))))
    ((BS2 b0 c0 s0)
      (let-match erased v (N2 _ x1 d1 w1 dd1) (absurd NZ) (absurd N1))
      (let-match erased w (N1 _ x2 _ w2 dd2) (absurd NZ) (absurd N2))
      (let ((erased ih)) (numeral-succ b0 c0 x1 x2 s0 w1 w2))
      (let-match erased ih (Refl _ _))
      (let-match erased dd2 (DS _ bb ddx) (absurd D0))
      (let ((erased ed)) (double-fn x1 d1 bb dd1 ddx))
      (match erased ed _ ((Refl _ _) (Refl (Nat) n))))))

(def-adts $ (Char : -> Type)
  enum newtype
  (many MkChar : (many (U8) u) -> (Char)))

(def-adts
  ((CharLt : ((Char) a) ((Char) b) -> Type)
    enum
    (many MkCharLt : (erased (Nat) m) (erased (Nat) n)
                     (erased (Lt m u8-modulus) pm) (erased (Lt n u8-modulus) pn)
                     (erased (Lt m n) p) -> (CharLt (MkChar (MkU8 m pm)) (MkChar (MkU8 n pn))))))

(def-lvl char-lvl)

; A Char is its code at runtime, so this is u62-cmp: the arguments coerce down through both newtypes and
; the result back up, the Coercible for it built by an erased match that leaves no code behind.
(def-fns char-lvl $ (many char-cmp at u62-cmp : (many (Char) a) (many (Char) b) ->
    (many (Cmp (Char) CharLt a b) c))
  (let-match erased a (MkChar ua))
  (let-match erased ua (MkU8 ma pa))
  (let-match erased b (MkChar ub))
  (let-match erased ub (MkU8 nb pb))
  (let ((many ka)) (coerce a (coercible-trans (coercible-sym (coercible-wrap (Shared) MkChar ua))
                                            (coercible-sym (coercible-wrap (Shared) MkU8 ma pa)))))
  (let ((many kb)) (coerce b (coercible-trans (coercible-sym (coercible-wrap (Shared) MkChar ub))
                                            (coercible-sym (coercible-wrap (Shared) MkU8 nb pb)))))
  (let ((many r)) (delegate (u62-cmp ka kb (lt-trans _ _ _ pa u8-below-u62) (lt-trans _ _ _ pb u8-below-u62))))
  (let ((erased _) (erased cr))
    (match erased r (((Cmp (Char) CharLt a b) c2)
                     ((Coercible (Shared) (Cmp (Nat) Lt ka kb) r (Shared) (Cmp (Char) CharLt a b) c2) cc))
      ((CLt _ _ _ _ p)
        (values (CLt (Char) CharLt a b (MkCharLt ma nb pa pb p))
                (coercible-ctor (Shared) CLt (Nat) (Char) Lt CharLt ka a kb b p (MkCharLt ma nb pa pb p))))
      ((CEq _ _ _)
        (let-match erased (lt-unique ma u8-modulus pa pb) (Refl _ _))
        (values (CEq (Char) CharLt a)
                (coercible-ctor (Shared) CEq (Nat) (Char) Lt CharLt ka a)))
      ((CGt _ _ _ _ q)
        (values (CGt (Char) CharLt a b (MkCharLt nb ma pb pa q))
                (coercible-ctor (Shared) CGt (Nat) (Char) Lt CharLt ka a kb b q (MkCharLt nb ma pb pa q))))))
  (coerce r cr))

(def-fns char-lvl $ (many char-eq at u62-eq : (many (Char) a) (many (Char) b) ->
    (many (EqDec (Char) CharLt a b) e))
  (let-match erased a (MkChar ua))
  (let-match erased ua (MkU8 ma pa))
  (let-match erased b (MkChar ub))
  (let-match erased ub (MkU8 nb pb))
  (let ((many ka)) (coerce a (coercible-trans (coercible-sym (coercible-wrap (Shared) MkChar ua))
                                            (coercible-sym (coercible-wrap (Shared) MkU8 ma pa)))))
  (let ((many kb)) (coerce b (coercible-trans (coercible-sym (coercible-wrap (Shared) MkChar ub))
                                            (coercible-sym (coercible-wrap (Shared) MkU8 nb pb)))))
  (let ((many r)) (delegate (u62-eq ka kb (lt-trans _ _ _ pa u8-below-u62) (lt-trans _ _ _ pb u8-below-u62))))
  (let ((erased _) (erased cr))
    (match erased r (((EqDec (Char) CharLt a b) e2)
                     ((Coercible (Shared) (EqDec (Nat) Lt ka kb) r (Shared) (EqDec (Char) CharLt a b) e2) cc))
      ((Equal _ _ _)
        (let-match erased (lt-unique ma u8-modulus pa pb) (Refl _ _))
        (values (Equal (Char) CharLt a)
                (coercible-ctor (Shared) Equal (Nat) (Char) Lt CharLt ka a)))
      ((Unequal _ _ _ _ d)
        (let ((erased d2))
          (match erased d (((Apart (Char) CharLt a b) x))
            ((ApLt _ _ _ _ p) (ApLt (Char) CharLt a b (MkCharLt ma nb pa pb p)))
            ((ApGt _ _ _ _ q) (ApGt (Char) CharLt a b (MkCharLt nb ma pb pa q)))))
        (values (Unequal (Char) CharLt a b d2)
                (coercible-ctor (Shared) Unequal (Nat) (Char) Lt CharLt ka a kb b d d2)))))
  (coerce r cr))

(def-fns char-lvl $ (many char-lt-dec at u62-lt-dec : (many (Char) a) (many (Char) b) ->
    (many (Dec (Char) CharLt a b) d))
  (let-match erased a (MkChar ua))
  (let-match erased ua (MkU8 ma pa))
  (let-match erased b (MkChar ub))
  (let-match erased ub (MkU8 nb pb))
  (let ((many ka)) (coerce a (coercible-trans (coercible-sym (coercible-wrap (Shared) MkChar ua))
                                            (coercible-sym (coercible-wrap (Shared) MkU8 ma pa)))))
  (let ((many kb)) (coerce b (coercible-trans (coercible-sym (coercible-wrap (Shared) MkChar ub))
                                            (coercible-sym (coercible-wrap (Shared) MkU8 nb pb)))))
  (let ((many r)) (delegate (u62-lt-dec ka kb (lt-trans _ _ _ pa u8-below-u62) (lt-trans _ _ _ pb u8-below-u62))))
  (let ((erased _) (erased cr))
    (match erased r (((Dec (Char) CharLt a b) d2)
                     ((Coercible (Shared) (Dec (Nat) Lt ka kb) r (Shared) (Dec (Char) CharLt a b) d2) cc))
      ((Yes _ _ _ _ p)
        (values (Yes (Char) CharLt a b (MkCharLt ma nb pa pb p))
                (coercible-ctor (Shared) Yes (Nat) (Char) Lt CharLt ka a kb b p (MkCharLt ma nb pa pb p))))
      ((No _ _ _ _ q)
        (let ((erased q2))
          (match erased q (((Le (Char) CharLt b a) x))
            ((LeLt _ _ _ _ s) (LeLt (Char) CharLt b a (MkCharLt nb ma pb pa s)))
            ((LeEq _ _ _)
              (let-match erased (lt-unique ma u8-modulus pa pb) (Refl _ _))
              (LeEq (Char) CharLt a))))
        (values (No (Char) CharLt a b q2)
                (coercible-ctor (Shared) No (Nat) (Char) Lt CharLt ka a kb b q q2)))))
  (coerce r cr))

(def-adts $ (String : -> Type)
  enum extern
  (many SNil : -> (String))
  (many SCons : (many (Char) c) (many (String) rest) -> (String)))

;! warn SCons copies the whole string, O(n); build a `Rope` and `flatten` it once

(def-adts
  ((Append : ((String) a) ((String) b) ((String) c) -> Type)
    enum
    (many AppNil : (erased (String) b) -> (Append (SNil) b b))
    (many AppCons : (erased (Char) ch) (erased (String) a) (erased (String) b) (erased (String) c) (erased (Append a b c) q)
       -> (Append (SCons ch a) b (SCons ch c)))))

(def-adts
  ((SRevOnto : ((String) st) ((String) rest) ((String) s) -> Type)
    enum
    (many SRevNil : (erased (String) s) -> (SRevOnto (SNil) s s))
    (many SRevCons : (erased (Char) c) (erased (String) st) (erased (String) rest) (erased (String) s)
       (erased (SRevOnto st (SCons c rest) s) p) -> (SRevOnto (SCons c st) rest s))))

;! suppress warn SCons

(def-fns _ $ (many str-unload : (subterm many (String) rest) (many (String) st) (erased (String) s) (erased (SRevOnto st rest s) p) ->
    (many (String) r) (erased (SRevOnto r (SNil) s) q))
  (let-match many rest (SCons c rest1) ((SNil) (values st p)))
  (tail $ str-unload rest1 (SCons c st) s (SRevCons c st rest1 s p)))

(def-fns _ $ (many append-reload : (subterm many (String) st) (erased (String) a0) (erased (String) a) (erased (SRevOnto st a0 a) p)
    (erased (String) b) (many (String) c0) (erased (Append a0 b c0) q) -> (many (String) c) (erased (Append a b c) r))
  (let-match many st (SCons ch st1) ((SNil) (let-match erased p (SRevNil _) (absurd SRevCons)) (values c0 q)))
  (let-match erased p (SRevCons _ _ _ _ p1) (absurd SRevNil))
  (tail $ append-reload st1 (SCons ch a0) a p1 b (SCons ch c0) (AppCons ch a0 b c0 q)))

(def-fns _ $ (many extern append : (subterm many (String) a) (many (String) b) -> (many (String) c) (erased (Append a b c) p))
  (let ((many st) (erased p)) (str-unload a (SNil) a (SRevNil a)))
  (tail $ append-reload st (SNil) a p b b (AppNil b)))

(def-lvl str-lvl)

(def-fns str-lvl $ (many extern trim : (many (String) s) -> (many s is t))
  s)

(def-fns str-lvl $ (many str-append at append : (many (String) a) (many (String) b) -> (many (String) c))
  (let ((many c) (erased _)) (delegate (append a b)))
  c)

(def-adts
  ((StrLt : ((String) a) ((String) b) -> Type)
    enum
    (many SLtNil : (erased (Char) d) (erased (String) t) -> (StrLt (SNil) (SCons d t)))
    (many SLtHead : (erased (Char) c) (erased (Char) d) (erased (String) s) (erased (String) t) (erased (CharLt c d) p) -> (StrLt (SCons c s) (SCons d t)))
    (many SLtTail : (erased (Char) c) (erased (String) s) (erased (String) t) (erased (StrLt s t) p) -> (StrLt (SCons c s) (SCons c t)))))

(def-fns _ $ (erased srev-fn : (erased (String) st) (erased (String) x) (erased (String) a) (erased (String) b)
    (subterm erased (SRevOnto st x a) pa) (erased (SRevOnto st x b) pb) -> (erased (Eq (String) a b) e))
  (let-match erased pa (SRevCons c st1 _ _ pa1)
    ((SRevNil _) (let-match erased pb (SRevNil _) (absurd SRevCons)) (Refl (String) a)))
  (let-match erased pb (SRevCons _ _ _ _ pb1) (absurd SRevNil))
  (srev-fn st1 (SCons c x) a b pa1 pb1))

(def-fns _ $ (erased str-lt-lift : (erased (String) st) (erased (String) s) (erased (String) t) (erased (String) a) (erased (String) b)
    (subterm erased (SRevOnto st s a) pa) (erased (SRevOnto st t b) pb) (erased (StrLt s t) p) -> (erased (StrLt a b) q))
  (let-match erased pa (SRevCons c st1 _ _ pa1)
    ((SRevNil _) (let-match erased pb (SRevNil _) (absurd SRevCons)) p))
  (let-match erased pb (SRevCons _ _ _ _ pb1) (absurd SRevNil))
  (str-lt-lift st1 (SCons c s) (SCons c t) a b pa1 pb1 (SLtTail c s t p)))

(def-fns _ $ (many str-cmp-from : (subterm many (String) s) (many (String) t) (erased (String) st) (erased (String) a) (erased (String) b)
    (erased (SRevOnto st s a) pa) (erased (SRevOnto st t b) pb) -> (many (Cmp (String) StrLt a b) r))
  (let-match many s (SCons c s1)
    ((SNil)
      (let-match many t (SCons d t1) ((SNil) (let-match erased (srev-fn st (SNil) a b pa pb) (Refl _ _)) (CEq _ _ a)))
      (CLt _ _ a b $ str-lt-lift st s t a b pa pb $ SLtNil d t1)))
  (let-match many t (SCons d t1) ((SNil) (CGt _ _ a b $ str-lt-lift st t s b a pb pa $ SLtNil c s1)))
  (let-match many (char-cmp c d) (CEq _ _ _)
    ((CLt _ _ _ _ p) (CLt _ _ a b $ str-lt-lift st s t a b pa pb $ SLtHead c d s1 t1 p))
    ((CGt _ _ _ _ p) (CGt _ _ a b $ str-lt-lift st t s b a pb pa $ SLtHead d c t1 s1 p)))
  (tail $ str-cmp-from s1 t1 (SCons c st) a b (SRevCons c st s1 a pa) (SRevCons c st t1 b pb)))

(def-fns _ $ (many extern str-cmp : (subterm many (String) a) (many (String) b) -> (many (Cmp (String) StrLt a b) r))
  (tail $ str-cmp-from a b (SNil) a b (SRevNil a) (SRevNil b)))

(def-fns _ $ (many str-eq-from : (subterm many (String) s) (many (String) t) (erased (String) st) (erased (String) a) (erased (String) b)
    (erased (SRevOnto st s a) pa) (erased (SRevOnto st t b) pb) -> (many (EqDec (String) StrLt a b) r))
  (let-match many s (SCons c s1)
    ((SNil)
      (let-match many t (SCons d t1) ((SNil) (let-match erased (srev-fn st (SNil) a b pa pb) (Refl _ _)) (Equal _ _ a)))
      (Unequal _ _ a b $ ApLt _ _ a b $ str-lt-lift st s t a b pa pb $ SLtNil d t1)))
  (let-match many t (SCons d t1) ((SNil) (Unequal _ _ a b $ ApGt _ _ a b $ str-lt-lift st t s b a pb pa $ SLtNil c s1)))
  (let-match many (char-eq c d) (Equal _ _ _)
    ((Unequal _ _ _ _ dc)
      (Unequal _ _ a b $ match erased dc _
        ((ApLt _ _ _ _ p) (ApLt _ _ a b $ str-lt-lift st s t a b pa pb $ SLtHead c d s1 t1 p))
        ((ApGt _ _ _ _ p) (ApGt _ _ a b $ str-lt-lift st t s b a pb pa $ SLtHead d c t1 s1 p)))))
  (tail $ str-eq-from s1 t1 (SCons c st) a b (SRevCons c st s1 a pa) (SRevCons c st t1 b pb)))

(def-fns _ $ (many extern str-eq : (subterm many (String) a) (many (String) b) -> (many (EqDec (String) StrLt a b) r))
  (tail $ str-eq-from a b (SNil) a b (SRevNil a) (SRevNil b)))

(def-adts
  ((StrLength : ((String) s) ((Nat) n) -> Type)
    enum
    (many SLenNil : -> (StrLength (SNil) (Zero)))
    (many SLenCons : (erased (Char) c) (erased (String) s) (erased (Nat) n) (erased (StrLength s n) p) -> (StrLength (SCons c s) (Succ n)))))

(def-fns _ $ (many str-length-from : (subterm many (String) s) (many (Nat) j) ->
    (many (Nat) n) (erased (Nat) l) (erased (StrLength s l) p) (erased (Add j l n) a))
  (let-match many s (SCons c rest) ((SNil) (values j (Zero) (SLenNil) (add-zero-right j))))
  (let ((many n) (erased l1) (erased p1) (erased a1)) (tail $ str-length-from rest (Succ j)))
  (values n (Succ l1) (SLenCons c rest l1 p1) (add-unshift j l1 n a1)))

(def-fns _ $ (many extern str-length : (subterm many (String) s) -> (many (Nat) n) (erased (StrLength s n) p))
  (let ((many n) (erased _) (erased p) (erased a)) (str-length-from s (Zero)))
  (let-match erased a (AddZero _))
  (values n p))

(def-fns _ $ (many str-split-reload : (subterm many (String) st) (many (String) a0) (erased (String) x) (many (String) b) (erased (String) s)
    (erased (SRevOnto st x s) ps) (erased (Append a0 b x) ap) (erased (Nat) m) (erased (StrLength a0 m) la)
    (erased (Nat) j) (erased (StrLength st j) ls) (erased (Nat) k) (erased (Add j m k) ak) ->
    (many (String) a) (many b is b2) (erased (Append a b s) p) (erased (StrLength a k) lk))
  (let-match many st (SCons c st1)
    ((SNil)
      (let-match erased ps (SRevNil _) (absurd SRevCons))
      (let-match erased ls (SLenNil))
      (let-match erased ak (AddZero _))
      (values a0 b ap la)))
  (let-match erased ps (SRevCons _ _ _ _ ps1) (absurd SRevNil))
  (let-match erased ls (SLenCons _ _ j1 ls1))
  (tail $ str-split-reload st1 (SCons c a0) (SCons c x) b s ps1 (AppCons c a0 b x ap) (Succ m) (SLenCons c a0 m la)
    j1 ls1 k (add-unshift j1 m k ak)))

(def-fns _ $ (many str-split-unload : (subterm many (Nat) r) (many (String) rest) (many (String) st) (erased (String) s) (erased (SRevOnto st rest s) ps)
    (erased (Nat) len) (erased (StrLength rest len) l) (erased (Lt r (Succ len)) le)
    (erased (Nat) j) (erased (StrLength st j) ls) (erased (Nat) k) (erased (Add r j k) ak) ->
    (many (String) a) (many (String) b) (erased (Append a b s) p) (erased (StrLength a k) la))
  (let-match many r (Succ r1)
    ((Zero)
      (let-match erased ak (AddZero _))
      (tail $ str-split-reload st (SNil) rest rest s ps (AppNil rest) (Zero) (SLenNil) j ls k (add-zero-right j))))
  (let-match many rest (SCons c rest1) (absurd (SNil) (let-match erased l (SLenNil)) (let-match erased le (LtS _ _ q)) q))
  (let-match erased l (SLenCons _ _ len1 l1))
  (let-match erased le (LtS _ _ q))
  (tail $ str-split-unload r1 rest1 (SCons c st) s (SRevCons c st rest1 s ps) len1 l1 q (Succ j) (SLenCons c st j ls) k (add-unshift r1 j k ak)))

(def-fns _ $ (many extern str-split : (many (String) s) (subterm many (Nat) k) (erased (Nat) len) (erased (StrLength s len) l) (erased (Lt k (Succ len)) le) ->
    (many (String) a) (many (String) b) (erased (Append a b s) p) (erased (StrLength a k) la))
  (tail $ str-split-unload k s (SNil) s (SRevNil s) len l le (Zero) (SLenNil) k (add-zero-right k)))

;! restore warn SCons

(def-fns _ $ (many extern str-get : (many (String) s) (subterm many (Nat) i) (erased (Nat) len) (erased (StrLength s len) l) (erased (Lt i len) lt) ->
    (many (Char) c) (erased (String) a) (erased (String) b) (erased (Append a (SCons c b) s) p) (erased (StrLength a i) la))
  (let-match many s (SCons d rest) (absurd (SNil) (let-match erased l (SLenNil)) lt))
  (let-match erased l (SLenCons _ _ len1 l1))
  (let-match many i (Succ i1) ((Zero) (values d (SNil) rest (AppNil _) (SLenNil))))
  (let-match erased lt (LtS _ _ q))
  (let ((many c) (erased a1) (erased b) (erased p) (erased la1)) (tail $ str-get rest i1 len1 l1 q))
  (values c (SCons d a1) b (AppCons d a1 (SCons c b) rest p) (SLenCons d a1 i1 la1)))

(def-adts $ (Rope : -> Type)
  enum
  (many REmpty : -> (Rope))
  (many RStr : (many (String) s) -> (Rope))
  (many RCat : (many (Rope) a) (many (Rope) b) -> (Rope))
  (many RChar : (many (Char) c) -> (Rope)))

(def-adts
  ((Flat : ((Rope) r) ((String) s) -> Type)
    enum
    (many FlatEmpty : -> (Flat (REmpty) (SNil)))
    (many FlatStr : (erased (String) s) -> (Flat (RStr s) s))
    (many FlatCat : (erased (Rope) a) (erased (Rope) b) (erased (String) s1) (erased (String) s2) (erased (String) s)
                    (erased (Flat a s1) p) (erased (Flat b s2) q) (erased (Append s1 s2 s) ap) -> (Flat (RCat a b) s))
    (many FlatChar : (erased (Char) c) -> (Flat (RChar c) (SCons c (SNil))))))

;! suppress warn SCons

(def-adts
  ((RopeOnto : ((Rope) r) ((String) acc) ((String) out) -> Type)
    enum
    (many MkRopeOnto : (erased (Rope) r) (erased (String) s) (erased (String) acc) (erased (String) out)
       (erased (Flat r s) p) (erased (Append s acc out) q) -> (RopeOnto r acc out)))
  ((FlatAdapt : ((Rope) r) ((String) acc) ((Rope) r0) ((String) acc0) -> Type)
    enum
    (many FaId : (erased (Rope) r) (erased (String) acc) -> (FlatAdapt r acc r acc))
    (many FaLeft : (erased (Rope) a) (erased (Rope) b) (erased (String) acc) (erased (String) x) (erased (Rope) r0) (erased (String) acc0)
       (erased (RopeOnto b acc x) fb) (erased (FlatAdapt (RCat a b) acc r0 acc0) h) -> (FlatAdapt a x r0 acc0)))
  ((Nodes : ((Rope) r) ((Nat) n) -> Type)
    enum
    (many NdEmpty : -> (Nodes (REmpty) (Succ (Zero))))
    (many NdStr : (erased (String) s) -> (Nodes (RStr s) (Succ (Zero))))
    (many NdChar : (erased (Char) c) -> (Nodes (RChar c) (Succ (Zero))))
    (many NdCat : (erased (Rope) a) (erased (Rope) b) (erased (Nat) na) (erased (Nat) nb) (erased (Nat) m)
       (erased (Nodes a na) pa) (erased (Nodes b nb) pb) (erased (Add nb na m) s) -> (Nodes (RCat a b) (Succ m)))))

(def-adts
  ((FlatStack : ((Rope) root) ((Rope) r) ((String) acc) ((Nat) n) -> Type)
    enum
    (many FsTop : (erased (Rope) root) -> (FlatStack root root (SNil) (Zero)))
    (many FsLeft : (many (Rope) a) (erased (Rope) b) (erased (String) acc) (erased (Rope) root) (erased (Rope) r0) (erased (String) acc0)
       (erased (Nat) na) (erased (Nat) k) (erased (Nat) n) (erased (Nodes a na) pa) (erased (Add na k n) s)
       (erased (FlatAdapt (RCat a b) acc r0 acc0) h) (many (FlatStack root r0 acc0 k) below) -> (FlatStack root b acc n)))
  ((RopeStep : ((Rope) r) ((String) acc) ((Nat) n) -> Type)
    enum
    (many StepCat : (many (Rope) a) (many (Rope) b) (erased (String) acc) (erased (Nat) na) (erased (Nat) nb) (erased (Nat) m)
       (erased (Nodes a na) pa) (erased (Nodes b nb) pb) (erased (Add nb na m) s) -> (RopeStep (RCat a b) acc (Succ m)))
    (many StepLeaf : (erased (Rope) r) (erased (String) acc) (many (String) x) (erased (RopeOnto r acc x) f)
       -> (RopeStep r acc (Succ (Zero))))))

(def-fns _ $ (erased append-reassoc : (erased (String) sa) (erased (String) sb) (erased (String) acc) (erased (String) x) (erased (String) out)
    (erased (Append sb acc x) p) (subterm erased (Append sa x out) q) -> (erased (String) s) (erased (Append sa sb s) r) (erased (Append s acc out) t))
  (let-match erased q (AppCons ch sa1 _ out1 q1) ((AppNil _) (values sb (AppNil sb) p)))
  (let ((erased s1) (erased r1) (erased t1)) (append-reassoc sa1 sb acc x out1 p q1))
  (values (SCons ch s1) (AppCons ch sa1 sb s1 r1) (AppCons ch s1 acc out1 t1)))

(def-fns _ $ (erased append-nil-eq : (erased (String) s) (erased (String) out) (subterm erased (Append s (SNil) out) q) ->
    (erased (Eq (String) s out) e))
  (let-match erased q (AppCons _ s1 _ out1 q1) ((AppNil _) (Refl (String) s)))
  (let-match erased (append-nil-eq s1 out1 q1) (Refl _ _))
  (Refl (String) s))

(def-fns _ $ (erased flat-adapt : (erased (Rope) r) (erased (String) acc) (erased (Rope) r0) (erased (String) acc0) (erased (String) out)
    (subterm erased (FlatAdapt r acc r0 acc0) h) (erased (RopeOnto r acc out) f) -> (erased (RopeOnto r0 acc0 out) f0))
  (let-match erased h (FaLeft _ b acc1 _ _ _ fb h1) ((FaId _ _) f))
  (let-match erased fb (MkRopeOnto _ sb _ _ pb qb))
  (let-match erased f (MkRopeOnto _ sa _ _ pa qa))
  (let ((erased s) (erased r1) (erased t)) (append-reassoc sa sb acc1 acc out qb qa))
  (flat-adapt (RCat r b) acc1 r0 acc0 out h1 (MkRopeOnto (RCat r b) s acc1 out (FlatCat r b sa sb s pa pb r1) t)))

(def-fns _ $ (erased nodes-of : (subterm erased (Rope) r) -> (erased (Nat) n) (erased (Nodes r n) p))
  (let-match erased r (RCat a b)
    ((REmpty) (values (Succ (Zero)) (NdEmpty)))
    ((RStr s) (values (Succ (Zero)) (NdStr s)))
    ((RChar c) (values (Succ (Zero)) (NdChar c))))
  (let ((erased na) (erased pa)) (nodes-of a))
  (let ((erased nb) (erased pb)) (nodes-of b))
  (let ((erased m) (erased s)) (add nb na))
  (values (Succ m) (NdCat a b na nb m pa pb s)))

(def-fns _ $ (many rope-step : (many (Rope) r) (many (String) acc) (erased (Nat) n) (erased (Nodes r n) nd) -> (many (RopeStep r acc n) st))
  (let-match many r (RCat a b)
    ((REmpty) (let-match erased nd (NdEmpty)) (StepLeaf r acc acc (MkRopeOnto r (SNil) acc acc (FlatEmpty) (AppNil acc))))
    ((RStr s)
      (let-match erased nd (NdStr _))
      (let ((many x) (erased ap)) (append s acc))
      (StepLeaf r acc x (MkRopeOnto r s acc x (FlatStr s) ap)))
    ((RChar c)
      (let-match erased nd (NdChar _))
      (StepLeaf r acc (SCons c acc) (MkRopeOnto r (SCons c (SNil)) acc (SCons c acc) (FlatChar c) (AppCons c (SNil) acc acc (AppNil acc))))))
  (let-match erased nd (NdCat _ _ na nb m pa pb s))
  (StepCat a b acc na nb m pa pb s))

;! restore warn SCons

(def-fns _ $ (many flatten-go : (subterm erased (Nat) fuel) (many (Rope) r) (many (String) acc)
    (erased (Rope) root) (erased (Rope) rr) (erased (String) aa) (erased (FlatAdapt r acc rr aa) h)
    (erased (Nat) n) (many (FlatStack root rr aa n) k) (erased (Nat) m) (erased (Nodes r m) nd) (erased (Add m n fuel) fa) ->
    (many (String) out) (erased (Flat root out) p))
  (match many (rope-step r acc m nd) _
    ((StepCat a b _ na nb m1 pa pb s)
      (let-match erased fa (AddSucc _ _ f1 fa1))
      (let ((erased n2) (erased s1) (erased s2)) (add-reassoc nb na n m1 f1 s fa1))
      (tail $ flatten-go f1 b acc root b acc (FaId b acc)
        n2 (FsLeft a b acc root rr aa na n n2 pa s1 h k) nb pb s2))
    ((StepLeaf _ _ x fo)
      (let-match erased fa (AddSucc _ _ _ fa1))
      (let-match erased fa1 (AddZero _))
      (let ((erased fr)) (flat-adapt r acc rr aa x h fo))
      (let-match many k (FsLeft a b acc1 _ r1 a1 na k2 _ la s h1 below)
        ((FsTop _)
          (let-match erased fr (MkRopeOnto _ s0 _ _ p q))
          (let-match erased (append-nil-eq s0 x q) (Refl _ _))
          (values x p)))
      (tail $ flatten-go n a x root r1 a1 (FaLeft a b acc1 x r1 a1 fr h1) k2 below na la s))))

(def-fns _ $ (many extern flatten : (subterm many (Rope) r) -> (many (String) s) (erased (Flat r s) p))
  (let ((erased m) (erased nd)) (nodes-of r))
  (tail $ flatten-go m r (SNil) r r (SNil) (FaId r (SNil)) (Zero) (FsTop r) m nd (add-zero-right m)))

(let ((many ten)) (Succ (Succ eight)))
(let ((many ten-dec)) (lt-dec (Zero) ten))
(comptime-match many ten-dec (Yes _ _ tda tdb ten-positive))
(let ((many ten-dec2)) (lt-dec (Succ (Zero)) ten))
(comptime-match many ten-dec2 (Yes _ _ tea teb ten-above-one))
(let ((many forty-eight)) (nat-add (nat-mul (Succ (Succ (Succ (Succ (Zero))))) ten) eight))

(def-fns _ $ (many digit-char : (many (Nat) d) -> (many (Char) c))
  (let ((many code)) (nat-add forty-eight d))
  (match many (lt-dec code u8-modulus) _
    ((Yes _ _ _ _ p) (MkChar $ MkU8 code p))
    ((No _ _ _ _ _) (MkChar $ MkU8 (Zero) u8-modulus-pos))))

(def-fns _ $ (many nat-digits : (subterm many (Nat) n) (many (Rope) acc) -> (many (Rope) r))
  (let-match many n (Succ n1) ((Zero) acc))
  (let ((many q) (many d) (erased m) (erased mm) (erased a) (erased _)) (divmod n ten ten-positive))
  (let ((erased lt)) (divmod-lt n1 ten q d m mm a ten-above-one))
  (tail $ nat-digits (subterm (lt-subterm q n lt)) q $ RCat (RChar $ digit-char d) acc))

(def-fns _ $ (many extern nat-str : (subterm many (Nat) n) -> (many (String) s))
  (let-match many n (Succ _) ((Zero) (SCons (digit-char (Zero)) (SNil))))
  (let ((many s) (erased _)) (flatten $ nat-digits n $ REmpty))
  s)

(def-adts $ (Unit : -> Type)
  enum
  (many MkUnit : -> (Unit)))

(def-adts $ (Bool : -> Type)
  enum
  (many BTrue : -> (Bool))
  (many BFalse : -> (Bool)))

(def-adts
  ((Maybe : (Type A) -> Type)
    enum
    (many None : (erased Type A) -> (Maybe A))
    (many Some : (erased Type A) (many A a) -> (Maybe A))))

(def-adts $ (ErasedMaybe : (Type A) -> Type)
  enum
  (many ENone : (erased Type A) -> (ErasedMaybe A))
  (many ESome : (erased Type A) (erased A a) -> (ErasedMaybe A)))

(def-adts
  ((Result : (Type A) -> Type)
    enum
    (many Ok : (erased Type A) (many A a) -> (Result A))
    (many Fail : (erased Type A) (many (String) message) -> (Result A))))

(def-adts
  ((List : (Type A) -> Type)
    enum
    (many Nil : (erased Type A) -> (List A))
    (many Cons : (erased Type A) (many A head) (many (List A) rest) -> (List A))))

(def-adts
  ((Length : (Type A) ((List A) xs) ((Nat) n) -> Type)
    enum
    (many LengthNil : (erased Type A) -> (Length A (Nil A) (Zero)))
    (many LengthCons : (erased Type A) (erased A x) (erased (List A) rest) (erased (Nat) n) (erased (Length A rest n) p)
       -> (Length A (Cons A x rest) (Succ n))))
  ((Nth : (Type A) ((List A) xs) ((Nat) i) (A x) -> Type)
    enum
    (many NthHere : (erased Type A) (erased A x) (erased (List A) rest) -> (Nth A (Cons A x rest) (Zero) x))
    (many NthThere : (erased Type A) (erased A y) (erased (List A) rest) (erased (Nat) i) (erased A x) (erased (Nth A rest i x) p)
       -> (Nth A (Cons A y rest) (Succ i) x)))
  ((SetNth : (Type A) ((List A) xs) ((Nat) i) (A y) ((List A) ys) -> Type)
    enum
    (many SetHere : (erased Type A) (erased A x) (erased A y) (erased (List A) rest)
       -> (SetNth A (Cons A x rest) (Zero) y (Cons A y rest)))
    (many SetThere : (erased Type A) (erased A x) (erased (List A) rest) (erased (Nat) i) (erased A y) (erased (List A) rest2)
                     (erased (SetNth A rest i y rest2) p)
                     -> (SetNth A (Cons A x rest) (Succ i) y (Cons A x rest2))))
  ((Repeat : (Type A) ((Nat) n) (A x) ((List A) xs) -> Type)
    enum
    (many RepeatNil : (erased Type A) (erased A x) -> (Repeat A (Zero) x (Nil A)))
    (many RepeatCons : (erased Type A) (erased (Nat) n) (erased A x) (erased (List A) xs) (erased (Repeat A n x xs) p)
       -> (Repeat A (Succ n) x (Cons A x xs)))))

(def-adts
  ((LRevOnto : (Type A) ((List A) st) ((List A) rest) ((List A) xs) -> Type)
    enum
    (many LRevNil : (erased Type A) (erased (List A) xs) -> (LRevOnto A (Nil A) xs xs))
    (many LRevCons : (erased Type A) (erased A x) (erased (List A) st) (erased (List A) rest) (erased (List A) xs)
       (erased (LRevOnto A st (Cons A x rest) xs) p) -> (LRevOnto A (Cons A x st) rest xs))))

(def-fns _ $ (many list-unload : (erased Type A) (subterm many (List A) rest) (many (List A) st) (erased (List A) xs)
    (erased (LRevOnto A st rest xs) p) -> (many (List A) r) (erased (LRevOnto A r (Nil A) xs) q))
  (let-match many rest (Cons _ hd rest1) ((Nil _) (values st p)))
  (tail $ list-unload A rest1 (Cons A hd st) xs (LRevCons _ _ st rest1 xs p)))

(def-fns _ $ (many list-reverse : (erased Type A) (many (List A) xs) -> (many (List A) r) (erased (LRevOnto A r (Nil A) xs) p))
  (tail $ list-unload A xs (Nil A) xs (LRevNil A xs)))

(def-fns _ $ (erased rev-fn : (erased Type A) (erased (List A) st x a b) (subterm erased (LRevOnto A st x a) pa) (erased (LRevOnto A st x b) pb) ->
    (erased (Eq (List A) a b) e))
  (let-match erased pa (LRevCons _ c st1 _ _ pa1) ((LRevNil _ _) (let-match erased pb (LRevNil _ _) (absurd LRevCons)) (Refl (List A) a)))
  (let-match erased pb (LRevCons _ _ _ _ _ pb1) (absurd LRevNil))
  (rev-fn A st1 (Cons A c x) a b pa1 pb1))

(def-adts
  ((Pair : (Type A) (Type B) -> Type)
    enum
    (many MkPair : (erased Type A) (erased Type B) (many A first) (many B second) -> (Pair A B))))

(def-adts $ (EntryKind : -> Type)
  enum
  (many IsFile : -> (EntryKind))
  (many IsDir : -> (EntryKind))
  (many IsOther : -> (EntryKind))
  (many Missing : -> (EntryKind)))

(def-adts $ (Change : -> Type)
  enum
  (many Changed : -> (Change))
  (many Unchanged : -> (Change)))

(def-lvl thunk-lvl)

(def-fns thunk-lvl $ (many thunk : (erased Type A) (erased (Level) L) (many A a) -> (many (Fn L -> (many A r)) k))
  (def-fns L $ (many held : -> (many A r)) a)
  held)

(def-fns thunk-lvl $ (many unique-thunk : (erased Type A) (erased (Level) L) (unique A a) -> (unique (UniqueFn L -> (unique A r)) k))
  (def-unique L $ (unique held : -> (unique A r)) a)
  held)

(def-adts $ (Usage : -> Type)
  enum
  (many MkUsage : (many (Nat) wall-ns) (many (Nat) user-ns) (many (Nat) sys-ns)
     (many (Nat) minor-words) (many (Nat) promoted-words) (many (Nat) major-words)
     (many (Nat) minor-gcs) (many (Nat) major-gcs) -> (Usage)))

(def-adts $ (Program : ((Level) L) -> Type)
  enum
  (many Exit : (erased (Level) L) (many (U8) code) -> (Program L))
  (many Continue : (erased (Level) L)
     (unique (UniqueFn L (unique (World) w at vacant-slot) -> (unique (World) w2 at w) (unique (Program L) p)) k)
     -> (Program L)))

(def-adts $ (Stopwatch : -> Type)
  enum
  (many Start : -> (Stopwatch))  ; allocates the answer, compacts the heap, then reads
  (many Stop : -> (Stopwatch)))  ; reads, then allocates the answer; no compaction

(def-adts $ (Exited : -> Type)
  enum
  (many MkExited : (many (U8) code) (many (String) out) (many (String) err) -> (Exited)))

(def-adts $ (ExecJob : -> Type)
  enum
  (many MkExecJob : (many (String) prog) (many (List (String)) args) (many (List (Pair (String) (String))) env)
     (many (Maybe (String)) dir) (many (String) stdin) -> (ExecJob)))

(def-adts $ (ExecResults : ((List (ExecJob)) jobs) -> Type)
  enum newtype
  (many MkExecResults : (erased (List (ExecJob)) jobs)
     (many (List (Result (Exited))) rs) (erased (Nat) n)
     (erased (Length (ExecJob) jobs n) p) (erased (Length (Result (Exited)) rs n) q)
     -> (ExecResults jobs)))

(def-adts $ (Request : (Type A) -> Type)
  enum
  (many WriteOut : (many (String) text) -> (Request (Unit)))
  (many WriteErr : (many (String) text) -> (Request (Unit)))
  (many ReadLine : -> (Request (Maybe (String))))  ; newline stripped; None at EOF
  (many ReadFile : (many (String) path) -> (Request (Result (String))))
  (many ReadFileIn : (many (String) dir) (many (String) path) -> (Request (Result (String))))
  (many WriteFile : (many (String) path) (many (String) text) -> (Request (Result (Unit))))
  (many GetArgs : -> (Request (List (String))))
  (many GetEnv : (many (String) name) -> (Request (Maybe (String))))
  (many GetEnvs : -> (Request (List (Pair (String) (String)))))
  (many AppendFile : (many (String) path) (many (String) text) -> (Request (Result (Unit))))
  (many ReadRemaining : -> (Request (String)))
  (many ListDir : (many (String) path) -> (Request (Result (List (String)))))  ; sorted, without . and ..
  (many GetCwd : -> (Request (String)))
  (many Stat : (many (String) path) -> (Request (Result (EntryKind))))  ; Missing if absent; Fail if unreadable
  (many MkDir : (many (String) path) -> (Request (Result (Change))))  ; one level
  (many DeleteFile : (many (String) path) -> (Request (Result (Change))))  ; Unchanged if absent
  (many DeleteDir : (many (String) path) -> (Request (Result (Change))))  ; Unchanged if absent
  (many ConfinePaths : (many (List (String)) reads) (many (List (String)) writes) -> (Request (Result (Unit))))
  (many ConfineOutputBytes : (many (Nat) bytes) -> (Request (Result (Unit))))
  (many Measure : (many (Stopwatch) s) -> (Request (Usage)))  ; totals since the Program began
  (many Exec : (many (Maybe (Nat)) max-parallel) (many (List (ExecJob)) jobs) -> (Request (ExecResults jobs))))

(def-adts $ (Array : (Type A) ((List A) xs) -> Type)
  enum extern
  (many ANil : (erased Type A) -> (Array A (Nil A)))
  (many ACons : (erased Type A) (erased (List A) xs)
                (unique A head) (unique (Array A xs) rest)
                -> (Array A (Cons A head xs))))

;! warn ACons copies the whole array, O(n); allocate with `array-new` and fill with `array-place`
;! warn Array copies the array's tail, O(n); read with `array-get` and `array-length`, or their `-many` forms at many

(def-opaque $ (Placed : ((Slot) s) (Type T) (T v) -> Type))

(def-prim $ (many place-at : (erased Type T) (unique T x) -> (unique (Placed (slot-of x) T x) p at x)))

(def-prim $ (many place-at-many : (erased Type T) (many T x) -> (many (Placed (slot-of x) T x) p at x)))

(def-prim $ (many unplace-at : (erased (Slot) s) (erased Type T) (erased T v) (unique (Placed s T v) p) ->
    (unique v is x at p)))

(def-prim $ (many unplace-at-many : (erased (Slot) s) (erased Type T) (erased T v) (many (Placed s T v) p) ->
    (many v is x at p)))

(def-prim $ (erased placed-slot : (erased (Slot) s) (erased Type T) (erased T v) (erased (Placed s T v) p) ->
    (erased (Eq (Slot) (slot-of p) s) e)))

(def-prim $ (erased placed-eq : (erased (Slot) s) (erased Type T) (erased T v)
    (erased (Placed s T v) p) (erased (Placed s T v) q) ->
    (erased (Eq (Placed s T v) p q) e)))

(def-adts $ (MaybeUninit : (Type A) -> Type)
  union newtype
  (many Vacant : (erased Type A) (many vacant-slot is s) -> (MaybeUninit A))
  (many Stale : (erased Type A) (many (Slot) s) (erased A v) (erased (Placed s A v) p) -> (MaybeUninit A))
  (many Init : (erased Type A) (unique A value) -> (MaybeUninit A)))

(def-adts $ (Plucked : (Type A) ((Slot) s) ((MaybeUninit A) m) ((MaybeUninit A) left) -> Type)
  enum
  (many PluckVacant : (erased Type A) ->
     (Plucked A vacant-slot (Vacant A vacant-slot) (Vacant A vacant-slot)))
  (many PluckStale : (erased Type A) (erased (Slot) s) (erased A v) (erased (Placed s A v) p) ->
     (Plucked A s (Stale A s v p) (Stale A s v p)))
  (many PluckInit : (erased Type A) (erased (Slot) s) (erased A x) (erased (Placed s A x) p) ->
     (Plucked A s (Init A x) (Stale A s x p))))

(def-adts $ (Copy : (Type A) -> Type)
  enum newtype
  (many MkCopy : (erased Type A) (many A v) -> (Copy A)))

(def-adts $ (SlotItem : (Type A) -> Type)
  enum newtype
  (many MkSlotItem : (erased Type A) (erased (Slot) s) (erased A v) (many (Placed s A v) p) -> (SlotItem A)))

(def-adts $ (USlotItem : (Type A) -> Type)
  enum newtype
  (many MkUSlotItem : (erased Type A) (erased (Slot) s) (erased A v) (unique (Placed s A v) p) -> (USlotItem A)))

(def-adts
  ((Imm : (Type A) (A v) -> Type)
    enum
    (many ImmNat : (erased (Nat) n) (erased (Lt n u62-modulus) p) -> (Imm (Nat) n))
    (many ImmCoerce : (erased (Sharing) sa) (erased Type A) (erased A a) (erased (Sharing) sb) (erased Type B) (erased B b)
       (erased (Coercible sa A a sb B b) c) (erased (Imm A a) p) -> (Imm B b))
    (many ImmVacant : -> (Imm (Slot) vacant-slot))
    (many ImmPlaced : (erased Type A) (erased A v) (erased (Imm A v) p) (erased (Slot) s) (erased (Placed s A v) q)
       -> (Imm (Slot) s))
    (many ImmFromSlot : (erased (Slot) s) (erased Type A) (erased A v) (erased (Imm (Slot) s) p) (erased (Placed s A v) q)
       -> (Imm (Placed s A v) q))))

(def-adts
  ((ImmAll : (Type A) ((List A) xs) -> Type)
    enum
    (many ImmAllNil : (erased Type A) -> (ImmAll A (Nil A)))
    (many ImmAllCons : (erased Type A) (erased A x) (erased (List A) xs) (erased (Imm A x) p) (erased (ImmAll A xs) q)
       -> (ImmAll A (Cons A x xs)))))

(def-adts
  ((AllInit : (Type A) ((List (MaybeUninit A)) xs) ((List A) ys) -> Type)
    enum
    (many AINil : (erased Type A) -> (AllInit A (Nil (MaybeUninit A)) (Nil A)))
    (many AICons : (erased Type A) (erased A x) (erased (List (MaybeUninit A)) rest) (erased (List A) rest2)
                   (erased (AllInit A rest rest2) p)
                   -> (AllInit A (Cons (MaybeUninit A) (Init A x) rest) (Cons A x rest2)))))

;! suppress warn ACons

(def-fns _ $ (many array-new-onto : (erased Type A) (subterm many (Nat) n) (erased (Nat) k) (erased (List (MaybeUninit A)) ys)
    (unique (Array (MaybeUninit A) ys) acc) (erased (Repeat (MaybeUninit A) k (Vacant A vacant-slot) ys) q) (erased (Nat) t) (erased (Add n k t) s) ->
    (erased (List (MaybeUninit A)) xs) (unique (Array (MaybeUninit A) xs) a) (erased (Repeat (MaybeUninit A) t (Vacant A vacant-slot) xs) p))
  (let-match many n (Succ n1) ((Zero) (let-match erased s (AddZero _)) (values ys acc q)))
  (tail $ array-new-onto A n1 (Succ k) (Cons (MaybeUninit A) (Vacant A vacant-slot) ys) (ACons _ _ (Vacant A vacant-slot) acc) (RepeatCons _ _ _ _ q) t (add-unshift n1 k t s)))

;! restore warn ACons

(def-fns _ $ (many extern array-new : (erased Type A) (subterm many (Nat) n) ->
    (erased (List (MaybeUninit A)) xs) (unique (Array (MaybeUninit A) xs) a)
    (erased (Repeat (MaybeUninit A) n (Vacant A vacant-slot) xs) p))
  (tail $ array-new-onto A n (Zero) (Nil _) (ANil _) (RepeatNil _ _) n (add-zero-right n)))

(def-fns _ $ (many extern array-swap : (erased Type A) (erased (List A) xs)
    (unique (Array A xs) a) (subterm many (Nat) i) (unique A x)
    (erased A m) (erased (Nth A xs i m) nth) ->
    (unique m is old) (erased (List A) ys) (unique (Array A ys) r at a)
    (erased (SetNth A xs i x ys) p))
  (let-match unique a (ACons _ xs1 hd tl u) (absurd (ANil _ _) nth))
  (match many i _
    ((Zero)
      (let-match erased nth (NthHere _ _ _) (absurd NthThere))
      (values hd (Cons A x xs1) (u _ _ x (at) tl) (SetHere _ _ _ _)))
    ((Succ i1)
      (let-match erased nth (NthThere _ _ _ _ _ q) (absurd NthHere))
      (let ((unique old) (erased ys1) (unique tl3) (erased p1)) (tail (array-swap _ _ tl i1 x _ q)))
      (values old (Cons A hd ys1) (at unique (u _ _ hd tl3)) (SetThere _ _ _ _ _ _ p1)))))

(def-fns _ $ (many at pluck-split : (erased Type A) (unique (MaybeUninit A) m) ->
    (unique m is v at m) (unique (MaybeUninit A) left at m) (erased (Plucked A (slot-of v) v left) pl))
  (match unique m (at ((m is v at m) ((MaybeUninit A) left at m) ((Plucked A (slot-of v) v left) pl)))
    ((Vacant _ s) (slot-self s) (values (Vacant _ s) (Vacant _ s) (PluckVacant _)))
    ((Stale _ s w q) (slot-self s) (values (Stale _ s w q) (Stale _ s w q) (PluckStale _ s w q)))
    ((Init _ x)
      (let ((erased q)) (place-at-many _ x))
      (values (Init _ x) (Stale _ (slot-of x) x q) (PluckInit _ (slot-of x) x q)))))

; The plucked element's leftover holds the element's own word: the old word stays in the array, which may
; keep the plucked value alive, a potential memory leak until the element is overwritten or put back.
(def-fns _ $ (many extern array-pluck : (erased Type A) (erased (List (MaybeUninit A)) xs)
    (unique (Array (MaybeUninit A) xs) a) (subterm many (Nat) i)
    (erased (MaybeUninit A) m) (erased (Nth (MaybeUninit A) xs i m) nth) ->
    (unique m is v) (erased (MaybeUninit A) left) (erased (Plucked A (slot-of v) v left) pl)
    (erased (List (MaybeUninit A)) ys) (unique (Array (MaybeUninit A) ys) r at a)
    (erased (SetNth (MaybeUninit A) xs i left ys) p))
  (let-match unique a (ACons _ xs1 hd tl u) (absurd (ANil _ _) nth))
  (match many i _
    ((Zero)
      (let-match erased nth (NthHere _ _ _) (absurd NthThere))
      (let ((unique v) (unique left) (erased pl)) (pluck-split _ hd))
      (values v left pl (Cons (MaybeUninit A) left xs1) (at unique (u _ _ left tl)) (SetHere _ _ _ _)))
    ((Succ i1)
      (let-match erased nth (NthThere _ _ _ _ _ q) (absurd NthHere))
      (let ((unique v) (erased left) (erased pl) (erased ys1) (unique tl3) (erased p1)) (tail (array-pluck _ _ tl i1 _ q)))
      (values v left pl (Cons (MaybeUninit A) hd ys1) (at unique (u _ _ hd tl3)) (SetThere _ _ _ _ _ _ p1)))))

; Puts a plucked element back into the slot it came from, which already holds its word, so the call is
; skipped (section 39): the marks are a promise and the function has no implementation.
(def-fns _ $ (many extern at array-unpluck : (erased Type A) (erased (List (MaybeUninit A)) xs)
    (unique (Array (MaybeUninit A) xs) a) (subterm many (Nat) i) (unique A x)
    (erased A w) (erased (Placed (slot-of x) A w) pw)
    (erased (Nth (MaybeUninit A) xs i (Stale A (slot-of x) w pw)) nth) ->
    (erased (List (MaybeUninit A)) ys) (unique (Array (MaybeUninit A) ys) r at a)
    (erased (SetNth (MaybeUninit A) xs i (Init A x) ys) p))
  (let-match unique a (ACons _ xs1 hd tl u) (absurd (ANil _ _) nth))
  (match many i (at (((List (MaybeUninit A)) ys) ((Array (MaybeUninit A) ys) r at a)
                     ((SetNth (MaybeUninit A) xs i (Init A x) ys) p)))
    ((Zero)
      (let-match erased nth (NthHere _ _ _) (absurd NthThere))
      (let-match unique hd (Stale _ s _ _))
      (slot-self s)
      (values (Cons (MaybeUninit A) (Init A x) xs1) (at unique (u _ _ (Init _ x) tl)) (SetHere _ _ _ _)))
    ((Succ i1)
      (let-match erased nth (NthThere _ _ _ _ _ q) (absurd NthHere))
      (let ((erased ys1) (unique tl3) (erased p1)) (at erased (array-unpluck _ _ tl i1 x _ _ q)))
      (values (Cons (MaybeUninit A) hd ys1) (at unique (u _ _ hd tl3)) (SetThere _ _ _ _ _ _ p1)))))

(def-fns _ $ (many extern array-place : (erased Type A) (erased (List A) xs)
    (unique (Array A xs) a) (many (Nat) i) (unique A x)
    (erased A m) (erased (Nth A xs i m) nth) ->
    (erased (List A) ys) (unique (Array A ys) r at a) (erased (SetNth A xs i x ys) p))
  (let ((unique _) (erased ys) (unique r) (erased p)) (array-swap _ _ a i x _ nth))
  (values ys r p))

(def-fns _ $ (many extern array-get : (erased Type A) (erased (List (Copy A)) xs)
    (unique (Array (Copy A) xs) a) (subterm many (Nat) i)
    (erased A x) (erased (Nth (Copy A) xs i (MkCopy A x)) nth) ->
    (many x is v) (unique a is r at a))
  (let-match unique a (ACons _ _ hd tl u) (absurd (ANil _ _) nth))
  (match many i _
    ((Zero)
      (let-match erased nth (NthHere _ _ _) (absurd NthThere))
      (let-match unique hd (MkCopy _ v))
      (values v (at unique (u _ _ (MkCopy _ v) tl))))
    ((Succ i1)
      (let-match erased nth (NthThere _ _ _ _ _ q) (absurd NthHere))
      (let ((many v) (unique tl3)) (tail (array-get _ _ tl i1 _ q)))
      (values v (at unique (u _ _ hd tl3))))))

(def-fns _ $ (many extern array-get-many : (erased Type A) (erased (List A) xs)
    (many (Array A xs) a) (subterm many (Nat) i)
    (erased A x) (erased (Nth A xs i x) nth) -> (many x is v))
  (let-match many a (ACons _ _ hd tl) (absurd (ANil _) nth))
  (match many i _
    ((Zero)
      (let-match erased nth (NthHere _ _ _) (absurd NthThere))
      hd)
    ((Succ i1)
      (let-match erased nth (NthThere _ _ _ _ _ q) (absurd NthHere))
      (tail (array-get-many _ _ tl i1 _ q)))))

; The Imm proofs let extraction skip OCaml's write barrier, measured ~4x faster.
(def-fns _ $ (many extern array-swap-imm : (erased Type A) (erased (List A) xs)
    (unique (Array A xs) a) (subterm many (Nat) i) (unique A x)
    (erased A m) (erased (Nth A xs i m) nth) (erased (Imm A m) im) (erased (Imm A x) ix) ->
    (unique m is old) (erased (List A) ys) (unique (Array A ys) r at a)
    (erased (SetNth A xs i x ys) p))
  (let-match unique a (ACons _ xs1 hd tl u) (absurd (ANil _ _) nth))
  (match many i _
    ((Zero)
      (let-match erased nth (NthHere _ _ _) (absurd NthThere))
      (values hd (Cons A x xs1)
        (u _ _ (imm (ImmPlaced _ _ im _ (place-at _ hd)) (ImmPlaced _ _ ix _ (place-at _ x))) x (at) tl)
        (SetHere _ _ _ _)))
    ((Succ i1)
      (let-match erased nth (NthThere _ _ _ _ _ q) (absurd NthHere))
      (let ((unique old) (erased ys1) (unique tl3) (erased p1)) (tail (array-swap-imm _ _ tl i1 x _ q im ix)))
      (values old (Cons A hd ys1) (at unique (u _ _ hd tl3)) (SetThere _ _ _ _ _ _ p1)))))

(def-fns _ $ (many extern array-place-imm : (erased Type A) (erased (List A) xs)
    (unique (Array A xs) a) (many (Nat) i) (unique A x)
    (erased A m) (erased (Nth A xs i m) nth) (erased (Imm A m) im) (erased (Imm A x) ix) ->
    (erased (List A) ys) (unique (Array A ys) r at a) (erased (SetNth A xs i x ys) p))
  (let ((unique _) (erased ys) (unique r) (erased p)) (array-swap-imm _ _ a i x _ nth im ix))
  (values ys r p))

(def-lvl array-length-lvl)

(def-fns _ $ (many extern array-length : (erased Type A) (erased (List A) xs)
    (subterm unique (Array A xs) a) -> (many (Nat) len) (erased (Length A xs len) p) (unique a is r at a))
  (def-fns array-length-lvl $ (many from : (erased (List A) ys) (subterm unique (Array A ys) b) (many (Nat) j) ->
      (many (Nat) n) (erased (Nat) k) (erased (Length A ys k) q) (erased (Add j k n) s) (unique b is r at b))
    (let-match unique b (ACons _ _ hd tl u) ((ANil _ u) (values j (Zero) (LengthNil _) (add-zero-right j) (at unique (u _)))))
    (let ((unique u2)) (cell-write unique u (ACons (slot-of hd) _)))
    (let ((many n) (erased k1) (erased q1) (erased s1) (unique tl2)) (tail $ from _ tl (Succ j)))
    (values n (Succ k1) (LengthCons _ _ _ _ q1) (add-unshift j k1 n s1) (at unique (u2 _ _ hd tl2))))
  (let ((many l) (erased _) (erased q) (erased s) (unique a1)) (from _ a (Zero)))
  (let-match erased s (AddZero _))
  (values l q a1))

(def-fns _ $ (many extern array-length-dec : (erased Type A) (erased (List A) xs)
    (subterm unique (Array A xs) a) ->
    (erased (Nat) len) (erased (Length A xs len) p) (many (Dec (Nat) Lt len array-limit) d) (unique a is r at a))
  (let ((many l) (erased p1) (unique a1)) (array-length _ _ a))
  (values l p1 (lt-pow2-dec l fifty-four array-limit array-limit-pow2) a1))

;! suppress warn Array

(def-fns _ $ (many array-length-many-from : (erased Type A) (erased (List A) xs) (subterm many (Array A xs) a) (many (Nat) j) ->
    (many (Nat) len) (erased (Nat) l) (erased (Length A xs l) p) (erased (Add j l len) s))
  (let-match many a (ACons _ _ _ tl) ((ANil _) (values j (Zero) (LengthNil _) (add-zero-right j))))
  (let ((many len) (erased l1) (erased p1) (erased s1)) (tail $ array-length-many-from _ _ tl (Succ j)))
  (values len (Succ l1) (LengthCons _ _ _ _ p1) (add-unshift j l1 len s1)))

;! restore warn Array

(def-fns _ $ (many extern array-length-many : (erased Type A) (erased (List A) xs)
    (subterm many (Array A xs) a) -> (many (Nat) len) (erased (Length A xs len) p))
  (let ((many len) (erased _) (erased p) (erased s)) (array-length-many-from _ _ a (Zero)))
  (let-match erased s (AddZero _))
  (values len p))

(def-fns _ $ (many extern array-length-dec-many : (erased Type A) (erased (List A) xs)
    (subterm many (Array A xs) a) ->
    (erased (Nat) len) (erased (Length A xs len) p) (many (Dec (Nat) Lt len array-limit) d))
  (let ((many l) (erased p1)) (array-length-many _ _ a))
  (values l p1 (lt-pow2-dec l fifty-four array-limit array-limit-pow2)))

;! suppress warn ACons

;! suppress warn Array

(def-fns _ $ (many array-unload : (erased Type A) (erased (List (Copy A)) rest) (subterm many (Array (Copy A) rest) a)
    (many (List (Copy A)) st) (erased (List (Copy A)) xs) (erased (LRevOnto (Copy A) st rest xs) p) ->
    (many (List (Copy A)) r) (erased (LRevOnto (Copy A) r (Nil (Copy A)) xs) q))
  (let-match many a (ACons _ rest1 hd tl) ((ANil _) (values st p)))
  (let-match many hd (MkCopy _ v))
  (tail $ array-unload A rest1 tl (Cons (Copy A) (MkCopy A v) st) xs (LRevCons _ _ st rest1 xs p)))

(def-fns _ $ (many array-reload : (erased Type A) (subterm many (List (Copy A)) st) (erased (List (Copy A)) ys)
    (unique (Array (Copy A) ys) acc) (erased (List (Copy A)) xs) (erased (LRevOnto (Copy A) st ys xs) p) -> (unique (Array (Copy A) xs) a))
  (let-match many st (Cons _ hd st1) ((Nil _) (let-match erased p (LRevNil _ _) (absurd LRevCons)) acc))
  (let-match many hd (MkCopy _ v))
  (let-match erased p (LRevCons _ _ _ _ _ p1) (absurd LRevNil))
  (tail $ array-reload A st1 (Cons (Copy A) (MkCopy A v) ys) (ACons _ _ (MkCopy _ v) acc) xs p1))

;! restore warn ACons

;! restore warn Array

(def-fns _ $ (many extern list-to-array : (erased Type A) (subterm many (List (Copy A)) xs) ->
    (unique (Array (Copy A) xs) a))
  (let ((many st) (erased p)) (list-unload (Copy A) xs (Nil _) xs (LRevNil _ xs)))
  (tail $ array-reload A st (Nil _) (ANil _) xs p))

;! suppress warn ACons

(def-fns _ $ (many array-make-onto : (erased Type A) (many A x) (subterm many (Nat) n) (erased (Nat) k) (erased (List (Copy A)) ys)
    (unique (Array (Copy A) ys) acc) (erased (Repeat (Copy A) k (MkCopy A x) ys) q) (erased (Nat) t) (erased (Add n k t) s) ->
    (erased (List (Copy A)) xs) (unique (Array (Copy A) xs) a) (erased (Repeat (Copy A) t (MkCopy A x) xs) p))
  (let-match many n (Succ n1) ((Zero) (let-match erased s (AddZero _)) (values ys acc q)))
  (tail $ array-make-onto A x n1 (Succ k) (Cons (Copy A) (MkCopy A x) ys) (ACons _ _ (MkCopy A x) acc) (RepeatCons _ _ _ _ q) t (add-unshift n1 k t s)))

;! restore warn ACons

(def-fns _ $ (many extern array-make : (erased Type A) (subterm many (Nat) n) (many A x) ->
    (erased (List (Copy A)) xs) (unique (Array (Copy A) xs) a) (erased (Repeat (Copy A) n (MkCopy A x) xs) p))
  (tail $ array-make-onto A x n (Zero) (Nil _) (ANil _) (RepeatNil _ _) n (add-zero-right n)))

(def-fns _ $ (erased init-witness : (erased Type A) (erased (List (MaybeUninit A)) xs) (erased (List A) ys)
    (erased (Array (MaybeUninit A) xs) a) (subterm erased (AllInit A xs ys) all) ->
    (erased (Array A ys) b)
    (erased (Coercible (Unique) (Array (MaybeUninit A) xs) a (Unique) (Array A ys) b) c))
  (let-match erased all (AICons _ x tl ys1 q)
    ((AINil _)
      (let-match erased a (ANil _))
      (values (ANil _) (coercible-ctor _ ANil (MaybeUninit A) A))))
  (let-match erased a (ACons _ _ _ rest))
  (let ((erased b1) (erased c1)) (init-witness _ _ _ rest q))
  (values (ACons _ _ x b1)
          (coercible-ctor _ ACons (MaybeUninit A) A tl ys1
             (coercible-sym (coercible-wrap _ Init _ x))
             c1)))

(def-adts $ (Bytes : ((List (U8)) xs) -> Type)
  enum extern
  (many BNil : -> (Bytes (Nil (U8))))
  (many BCons : (erased (List (U8)) xs) (many (U8) head) (unique (Bytes xs) rest) -> (Bytes (Cons (U8) head xs))))

;! warn BCons copies the whole buffer, O(n); allocate with `bytes-make` and fill with `bytes-set`
;! warn Bytes copies the buffer's tail, O(n); read with `bytes-get` and `bytes-length`, or their `-many` forms at many

(def-adts
  ((StrBytes : ((String) s) ((List (U8)) xs) -> Type)
    enum
    (many SBNil : -> (StrBytes (SNil) (Nil (U8))))
    (many SBCons : (erased (U8) u) (erased (String) s) (erased (List (U8)) xs) (erased (StrBytes s xs) p)
       -> (StrBytes (SCons (MkChar u) s) (Cons (U8) u xs)))))

;! suppress warn BCons

(def-fns _ $ (many bytes-repeat-onto : (many (U8) x) (subterm many (Nat) n) (erased (Nat) k) (erased (List (U8)) ys)
    (unique (Bytes ys) acc) (erased (Repeat (U8) k x ys) q) (erased (Nat) t) (erased (Add n k t) s) ->
    (erased (List (U8)) xs) (unique (Bytes xs) b) (erased (Repeat (U8) t x xs) p))
  (let-match many n (Succ n1) ((Zero) (let-match erased s (AddZero _)) (values ys acc q)))
  (tail $ bytes-repeat-onto x n1 (Succ k) (Cons (U8) x ys) (BCons _ x acc) (RepeatCons _ _ _ _ q) t (add-unshift n1 k t s)))

;! restore warn BCons

(def-fns _ $ (many extern bytes-make : (subterm many (Nat) n) (many (U8) x) ->
    (erased (List (U8)) xs) (unique (Bytes xs) b) (erased (Repeat (U8) n x xs) p))
  (tail $ bytes-repeat-onto x n (Zero) (Nil _) (BNil) (RepeatNil _ _) n (add-zero-right n)))

(def-fns _ $ (many extern bytes-get : (erased (List (U8)) xs) (unique (Bytes xs) b) (subterm many (Nat) i)
    (erased (U8) x) (erased (Nth (U8) xs i x) nth) -> (many x is v) (unique b is r at b))
  (let-match unique b (BCons _ hd tl u) (absurd (BNil) nth))
  (match many i _
    ((Zero)
      (let-match erased nth (NthHere _ _ _) (absurd NthThere))
      (values hd (at unique (u _ hd tl))))
    ((Succ i1)
      (let-match erased nth (NthThere _ _ _ _ _ q) (absurd NthHere))
      (let ((many v) (unique tl3)) (tail (bytes-get _ tl i1 _ q)))
      (values v (at unique (u _ hd tl3))))))

(def-fns _ $ (many extern bytes-get-many : (erased (List (U8)) xs) (many (Bytes xs) b) (subterm many (Nat) i)
    (erased (U8) x) (erased (Nth (U8) xs i x) nth) -> (many x is v))
  (let-match many b (BCons _ hd tl) (absurd BNil nth))
  (match many i _
    ((Zero) (let-match erased nth (NthHere _ _ _) (absurd NthThere)) hd)
    ((Succ i1)
      (let-match erased nth (NthThere _ _ _ _ _ q) (absurd NthHere))
      (tail (bytes-get-many _ tl i1 _ q)))))

(def-fns _ $ (many extern bytes-set : (erased (List (U8)) xs) (unique (Bytes xs) b) (subterm many (Nat) i) (many (U8) x)
    (erased (U8) m) (erased (Nth (U8) xs i m) nth) ->
    (erased (List (U8)) ys) (unique (Bytes ys) r at b) (erased (SetNth (U8) xs i x ys) p))
  (let-match unique b (BCons xs1 hd tl u) (absurd (BNil) nth))
  (match many i _
    ((Zero)
      (let-match erased nth (NthHere _ _ _) (absurd NthThere))
      (values (Cons (U8) x xs1) (u _ x (at) tl) (SetHere _ _ _ _)))
    ((Succ i1)
      (let-match erased nth (NthThere _ _ _ _ _ q) (absurd NthHere))
      (let ((erased ys1) (unique tl3) (erased p1)) (tail (bytes-set _ tl i1 x _ q)))
      (values (Cons (U8) hd ys1) (at unique (u _ hd tl3)) (SetThere _ _ _ _ _ _ p1)))))

(def-lvl bytes-length-lvl)

(def-fns _ $ (many extern bytes-length : (erased (List (U8)) xs) (subterm unique (Bytes xs) b) ->
    (many (Nat) len) (erased (Length (U8) xs len) p) (unique b is r at b))
  (def-fns bytes-length-lvl $ (many from : (erased (List (U8)) ys) (subterm unique (Bytes ys) c) (many (Nat) j) ->
      (many (Nat) n) (erased (Nat) k) (erased (Length (U8) ys k) q) (erased (Add j k n) s) (unique c is r at c))
    (let-match unique c (BCons _ hd tl u) ((BNil u) (values j (Zero) (LengthNil _) (add-zero-right j) (at unique (u)))))
    (let ((unique u2)) (cell-write unique u (BCons (slot-of hd) _)))
    (let ((many n) (erased k1) (erased q1) (erased s1) (unique tl2)) (tail $ from _ tl (Succ j)))
    (values n (Succ k1) (LengthCons _ _ _ _ q1) (add-unshift j k1 n s1) (at unique (u2 _ hd tl2))))
  (let ((many l) (erased _) (erased q) (erased s) (unique b1)) (from _ b (Zero)))
  (let-match erased s (AddZero _))
  (values l q b1))

(def-fns _ $ (many extern bytes-length-dec : (erased (List (U8)) xs) (subterm unique (Bytes xs) b) ->
    (erased (Nat) len) (erased (Length (U8) xs len) p) (many (Dec (Nat) Lt len bytes-limit) d) (unique b is r at b))
  (let ((many l) (erased p1) (unique b1)) (bytes-length _ b))
  (values l p1 (lt-pow2-dec l fifty-seven bytes-limit bytes-limit-pow2) b1))

;! suppress warn Bytes

(def-fns _ $ (many bytes-length-many-from : (erased (List (U8)) xs) (subterm many (Bytes xs) b) (many (Nat) j) ->
    (many (Nat) len) (erased (Nat) l) (erased (Length (U8) xs l) p) (erased (Add j l len) s))
  (let-match many b (BCons _ _ tl) ((BNil) (values j (Zero) (LengthNil _) (add-zero-right j))))
  (let ((many len) (erased l1) (erased p1) (erased s1)) (tail $ bytes-length-many-from _ tl (Succ j)))
  (values len (Succ l1) (LengthCons _ _ _ _ p1) (add-unshift j l1 len s1)))

;! restore warn Bytes

(def-fns _ $ (many extern bytes-length-many : (erased (List (U8)) xs) (subterm many (Bytes xs) b) ->
    (many (Nat) len) (erased (Length (U8) xs len) p))
  (let ((many len) (erased _) (erased p) (erased s)) (bytes-length-many-from _ b (Zero)))
  (let-match erased s (AddZero _))
  (values len p))

(def-fns _ $ (many extern bytes-length-dec-many : (erased (List (U8)) xs) (subterm many (Bytes xs) b) ->
    (erased (Nat) len) (erased (Length (U8) xs len) p) (many (Dec (Nat) Lt len bytes-limit) d))
  (let ((many l) (erased p1)) (bytes-length-many _ b))
  (values l p1 (lt-pow2-dec l fifty-seven bytes-limit bytes-limit-pow2)))

;! suppress warn BCons

(def-fns _ $ (many str-bytes-reload : (subterm many (String) st) (erased (String) s0) (erased (String) s) (erased (SRevOnto st s0 s) p)
    (erased (List (U8)) ys) (unique (Bytes ys) acc) (erased (StrBytes s0 ys) q) ->
    (erased (List (U8)) xs) (unique (Bytes xs) b) (erased (StrBytes s xs) r))
  (let-match many st (SCons c st1) ((SNil) (let-match erased p (SRevNil _) (absurd SRevCons)) (values ys acc q)))
  (let-match many c (MkChar u))
  (let-match erased p (SRevCons _ _ _ _ p1) (absurd SRevNil))
  (tail $ str-bytes-reload st1 (SCons (MkChar u) s0) s p1 (Cons (U8) u ys) (BCons _ u acc) (SBCons u s0 ys q)))

;! restore warn BCons

(def-fns _ $ (many extern str-bytes-copy : (subterm many (String) s) ->
    (erased (List (U8)) xs) (unique (Bytes xs) b) (erased (StrBytes s xs) p))
  (let ((many st) (erased p)) (str-unload s (SNil) s (SRevNil s)))
  (tail $ str-bytes-reload st (SNil) s p (Nil _) (BNil) (SBNil)))

;! suppress warn Bytes

;! suppress warn BCons

;! suppress warn SCons

(def-fns _ $ (many bytes-unload : (erased (List (U8)) rest) (subterm many (Bytes rest) b) (many (List (U8)) st) (erased (List (U8)) xs)
    (erased (LRevOnto (U8) st rest xs) p) -> (many (List (U8)) r) (erased (LRevOnto (U8) r (Nil (U8)) xs) q))
  (let-match many b (BCons rest1 hd tl) ((BNil) (values st p)))
  (tail $ bytes-unload rest1 tl (Cons (U8) hd st) xs (LRevCons _ _ st rest1 xs p)))

(def-fns _ $ (many bytes-reload : (subterm many (List (U8)) st) (erased (List (U8)) ys) (unique (Bytes ys) acc) (erased (List (U8)) xs)
    (erased (LRevOnto (U8) st ys xs) p) -> (unique (Bytes xs) b))
  (let-match many st (Cons _ hd st1) ((Nil _) (let-match erased p (LRevNil _ _) (absurd LRevCons)) acc))
  (let-match erased p (LRevCons _ _ _ _ _ p1) (absurd LRevNil))
  (tail $ bytes-reload st1 (Cons (U8) hd ys) (BCons _ hd acc) xs p1))

(def-fns _ $ (many bytes-str-reload : (subterm many (List (U8)) st) (erased (List (U8)) ys) (erased (List (U8)) xs) (erased (LRevOnto (U8) st ys xs) p)
    (many (String) acc) (erased (StrBytes acc ys) q) -> (many (String) s) (erased (StrBytes s xs) r))
  (let-match many st (Cons _ u st1) ((Nil _) (let-match erased p (LRevNil _ _) (absurd LRevCons)) (values acc q)))
  (let-match erased p (LRevCons _ _ _ _ _ p1) (absurd LRevNil))
  (tail $ bytes-str-reload st1 (Cons (U8) u ys) xs p1 (SCons (MkChar u) acc) (SBCons u acc ys q)))

;! restore warn Bytes

;! restore warn BCons

;! restore warn SCons

(def-fns _ $ (many extern bytes-str : (erased (List (U8)) xs) (subterm many (Bytes xs) b) ->
    (many (String) s) (erased (StrBytes s xs) p))
  (let ((many st) (erased p)) (bytes-unload _ b (Nil _) xs (LRevNil _ xs)))
  (tail $ bytes-str-reload st (Nil _) xs p (SNil) (SBNil)))



(def-fns _ $ (erased bytes-index-eq : (erased (List (U8)) xs) (subterm erased (Bytes xs) b) (erased (Bytes xs) c) -> (erased (Eq (Bytes xs) b c) e))
  (let-match erased b (BCons xs1 _ t) ((BNil) (let-match erased c (BNil) (absurd BCons)) (Refl (Bytes xs) b)))
  (let-match erased c (BCons _ _ t2) (absurd BNil))
  (let-match erased (bytes-index-eq xs1 t t2) (Refl _ _))
  (Refl (Bytes xs) b))



(def-fns _ $ (many extern bytes-copy : (erased (List (U8)) xs) (subterm many (Bytes xs) b) -> (unique b is c))
  (let ((many st) (erased p)) (bytes-unload _ b (Nil _) xs (LRevNil _ xs)))
  (let ((unique c)) (bytes-reload st (Nil _) (BNil) xs p))
  (let-match erased (bytes-index-eq xs b c) (Refl _ _))
  c)



(def-fns _ $ (erased array-index-eq : (erased Type A) (erased (List (Copy A)) xs) (subterm erased (Array (Copy A) xs) a) (erased (Array (Copy A) xs) c) ->
    (erased (Eq (Array (Copy A) xs) a c) e))
  (let-match erased a (ACons _ xs1 _ t) ((ANil _) (let-match erased c (ANil _) (absurd ACons)) (Refl (Array (Copy A) xs) a)))
  (let-match erased c (ACons _ _ _ t2) (absurd ANil))
  (let-match erased (array-index-eq A xs1 t t2) (Refl _ _))
  (Refl (Array (Copy A) xs) a))



(def-fns _ $ (many extern array-copy : (erased Type A) (erased (List (Copy A)) xs) (subterm many (Array (Copy A) xs) a) ->
    (unique a is c))
  (let ((many st) (erased p)) (array-unload A xs a (Nil _) xs (LRevNil _ xs)))
  (let ((unique c)) (array-reload A st (Nil _) (ANil _) xs p))
  (let-match erased (array-index-eq A xs a c) (Refl _ _))
  c)

(def-adts
  ((Splice : (Type A) ((List A) xs) ((Nat) i) ((Nat) n) ((List A) ys) ((List A) zs) -> Type)
    enum
    (many SpliceNil : (erased Type A) (erased (List A) xs) -> (Splice A xs (Zero) (Zero) (Nil A) xs))
    (many SpliceHere : (erased Type A) (erased A x) (erased A y) (erased (List A) xs) (erased (Nat) n) (erased (List A) ys) (erased (List A) zs)
       (erased (Splice A xs (Zero) n ys zs) p) -> (Splice A (Cons A x xs) (Zero) (Succ n) (Cons A y ys) (Cons A y zs)))
    (many SpliceThere : (erased Type A) (erased A x) (erased (List A) xs) (erased (Nat) i) (erased (Nat) n) (erased (List A) ys) (erased (List A) zs)
       (erased (Splice A xs i n ys zs) p) -> (Splice A (Cons A x xs) (Succ i) n ys (Cons A x zs)))))

(def-fns _ $ (erased splice-range : (erased Type A) (erased (List A) xs) (erased (Nat) len) (subterm erased (Length A xs len) l)
    (erased (Nat) i) (erased (Nat) n) (erased (Nat) e) (erased (Add i n e) a) (erased (Lt e (Succ len)) le) ->
    (erased (List A) ys) (erased (Splice A xs i n ys xs) p))
  (match erased a _
    ((AddZero _)
      (let-match erased n (Succ n1) ((Zero) (values (Nil A) (SpliceNil _ _))))
      (let-match erased l (LengthCons _ x _ _ l1) (absurd (LengthNil _) (let-match erased le (LtS _ _ z)) z))
      (let-match erased le (LtS _ _ le1))
      (let ((erased ys1) (erased p1)) (splice-range _ _ _ l1 (Zero) n1 n1 (AddZero n1) le1))
      (values (Cons A x ys1) (SpliceHere _ _ _ _ _ _ _ p1)))
    ((AddSucc i1 _ e1 a1)
      (let-match erased l (LengthCons _ _ _ _ l1) (absurd (LengthNil _) (let-match erased le (LtS _ _ z)) z))
      (let-match erased le (LtS _ _ le1))
      (let ((erased ys1) (erased p1)) (splice-range _ _ _ l1 i1 n e1 a1 le1))
      (values ys1 (SpliceThere _ _ _ _ _ _ _ p1)))))

;! suppress warn Bytes

(def-fns _ $ (many bytes-sub-unload : (erased (List (U8)) rest) (many (Bytes rest) b) (subterm many (Nat) n) (erased (List (U8)) zs)
    (erased (Splice (U8) rest (Zero) n zs rest) range) (many (List (U8)) st) (erased (List (U8)) ys) (erased (LRevOnto (U8) st zs ys) p) ->
    (many (List (U8)) r) (erased (LRevOnto (U8) r (Nil (U8)) ys) q))
  (let-match many n (Succ n1) ((Zero) (let-match erased range (SpliceNil _ _) (absurd SpliceHere) (absurd SpliceThere)) (values st p)))
  (let-match erased range (SpliceHere _ _ _ _ _ zs1 _ q) (absurd SpliceNil) (absurd SpliceThere))
  (let-match many b (BCons _ hd tl) (absurd BNil))
  (tail $ bytes-sub-unload _ tl n1 zs1 q (Cons (U8) hd st) ys (LRevCons _ _ st zs1 ys p)))

;! restore warn Bytes

(def-fns _ $ (many extern bytes-sub : (erased (List (U8)) xs) (subterm many (Bytes xs) b) (many (Nat) i) (many (Nat) n)
    (erased (List (U8)) ys) (erased (Splice (U8) xs i n ys xs) range) -> (unique (Bytes ys) c))
  (let-match many i (Succ i1)
    ((Zero)
      (let ((many st) (erased p)) (bytes-sub-unload _ b n _ range (Nil _) ys (LRevNil _ ys)))
      (tail $ bytes-reload st (Nil _) (BNil) ys p)))
  (let-match erased range (SpliceThere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceHere))
  (let-match many b (BCons _ _ tl) (absurd BNil))
  (tail $ bytes-sub _ tl i1 n _ q))

;! suppress warn Array

(def-fns _ $ (many array-sub-unload : (erased Type A) (erased (List (Copy A)) rest) (many (Array (Copy A) rest) a) (subterm many (Nat) n)
    (erased (List (Copy A)) zs) (erased (Splice (Copy A) rest (Zero) n zs rest) range)
    (many (List (Copy A)) st) (erased (List (Copy A)) ys) (erased (LRevOnto (Copy A) st zs ys) p) ->
    (many (List (Copy A)) r) (erased (LRevOnto (Copy A) r (Nil (Copy A)) ys) q))
  (let-match many n (Succ n1) ((Zero) (let-match erased range (SpliceNil _ _) (absurd SpliceHere) (absurd SpliceThere)) (values st p)))
  (let-match erased range (SpliceHere _ _ _ _ _ zs1 _ q) (absurd SpliceNil) (absurd SpliceThere))
  (let-match many a (ACons _ _ hd tl) (absurd ANil))
  (let-match many hd (MkCopy _ v))
  (tail $ array-sub-unload A _ tl n1 zs1 q (Cons (Copy A) (MkCopy A v) st) ys (LRevCons _ _ st zs1 ys p)))

;! restore warn Array

(def-fns _ $ (many extern array-sub : (erased Type A) (erased (List (Copy A)) xs) (subterm many (Array (Copy A) xs) a) (many (Nat) i) (many (Nat) n)
    (erased (List (Copy A)) ys) (erased (Splice (Copy A) xs i n ys xs) range) -> (unique (Array (Copy A) ys) c))
  (let-match many i (Succ i1)
    ((Zero)
      (let ((many st) (erased p)) (array-sub-unload A _ a n _ range (Nil _) ys (LRevNil _ ys)))
      (tail $ array-reload A st (Nil _) (ANil _) ys p)))
  (let-match erased range (SpliceThere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceHere))
  (let-match many a (ACons _ _ _ tl) (absurd ANil))
  (tail $ array-sub _ _ tl i1 n _ q))

(def-fns _ $ (many extern bytes-blit : (erased (List (U8)) xs ds ys old)
    (subterm unique (Bytes xs) src) (many (Nat) i) (subterm unique (Bytes ds) dst) (many (Nat) j n)
    (erased (Splice _ xs i n ys xs) from) (erased (Splice _ ds j n old ds) to) ->
    (erased (List (U8)) zs) (unique (Bytes zs) r at dst) (unique src is s at src) (erased (Splice _ ds j n ys zs) p))
  (let-match many i (Zero)
    ((Succ i1)
      (let-match erased from (SpliceThere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceHere))
      (let-match unique src (BCons _ h stl su) (absurd BNil))
      (let ((erased zs1) (unique dst3) (unique stl3) (erased p1)) (tail $ bytes-blit _ _ _ _ stl i1 dst j n q to))
      (values zs1 dst3 (at unique (su _ h stl3)) p1)))
  (let-match many j (Zero)
    ((Succ j1)
      (let-match unique dst (BCons _ dh dtl du) (absurd (BNil) to))
      (let-match erased to (SpliceThere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceHere))
      (let ((erased zs1) (unique dtl3) (unique src3) (erased p1)) (tail $ bytes-blit _ _ _ _ src (Zero) dtl j1 n from q2))
      (values (Cons (U8) dh zs1) (at unique (du _ dh dtl3)) src3 (SpliceThere _ _ _ _ _ _ _ p1))))
  (let-match many n (Succ n1)
    ((Zero)
      (let-match erased from (SpliceNil _ _) (absurd SpliceHere) (absurd SpliceThere))
      (values ds dst src (SpliceNil _ _))))
  (let-match erased from (SpliceHere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique dst (BCons _ _ dtl du) (absurd (BNil) to))
  (let-match erased to (SpliceHere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique src (BCons _ h stl su) (absurd BNil))
  (let ((unique du2)) (cell-write unique du (BCons (slot-of h) _)))
  (let ((erased zs1) (unique dtl3) (unique stl3) (erased p1)) (tail $ bytes-blit _ _ _ _ stl (Zero) dtl (Zero) n1 q q2))
  (values (Cons (U8) h zs1) (at unique (du2 _ h dtl3)) (at unique (su _ h stl3)) (SpliceHere _ _ _ _ _ _ _ p1)))

(def-fns _ $ (many extern bytes-blit-many : (erased (List (U8)) xs ds ys old)
    (subterm many (Bytes xs) src) (many (Nat) i) (subterm unique (Bytes ds) dst) (many (Nat) j n)
    (erased (Splice _ xs i n ys xs) from) (erased (Splice _ ds j n old ds) to) ->
    (erased (List (U8)) zs) (unique (Bytes zs) r at dst) (erased (Splice _ ds j n ys zs) p))
  (let-match many i (Zero)
    ((Succ i1)
      (let-match erased from (SpliceThere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceHere))
      (let-match many src (BCons _ _ stl) (absurd BNil))
      (tail $ bytes-blit-many _ _ _ _ stl i1 dst j n q to)))
  (let-match many j (Zero)
    ((Succ j1)
      (let-match unique dst (BCons _ dh dtl du) (absurd (BNil) to))
      (let-match erased to (SpliceThere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceHere))
      (let ((erased zs1) (unique dtl3) (erased p1)) (tail $ bytes-blit-many _ _ _ _ src (Zero) dtl j1 n from q2))
      (values (Cons (U8) dh zs1) (at unique (du _ dh dtl3)) (SpliceThere _ _ _ _ _ _ _ p1))))
  (let-match many n (Succ n1)
    ((Zero)
      (let-match erased from (SpliceNil _ _) (absurd SpliceHere) (absurd SpliceThere))
      (values ds dst (SpliceNil _ _))))
  (let-match erased from (SpliceHere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique dst (BCons _ _ dtl du) (absurd (BNil) to))
  (let-match erased to (SpliceHere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceThere))
  (let-match many src (BCons _ h stl) (absurd BNil))
  (let ((unique du2)) (cell-write unique du (BCons (slot-of h) _)))
  (let ((erased zs1) (unique dtl3) (erased p1)) (tail $ bytes-blit-many _ _ _ _ stl (Zero) dtl (Zero) n1 q q2))
  (values (Cons (U8) h zs1) (at unique (du2 _ h dtl3)) (SpliceHere _ _ _ _ _ _ _ p1)))

(def-fns _ $ (many extern array-blit : (erased Type A) (erased (List (Copy A)) xs ds ys old)
    (subterm unique (Array _ xs) src) (many (Nat) i) (subterm unique (Array _ ds) dst) (many (Nat) j n)
    (erased (Splice _ xs i n ys xs) from) (erased (Splice _ ds j n old ds) to) ->
    (erased (List (Copy A)) zs) (unique (Array _ zs) r at dst) (unique src is s at src) (erased (Splice _ ds j n ys zs) p))
  (let-match many i (Zero)
    ((Succ i1)
      (let-match erased from (SpliceThere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceHere))
      (let-match unique src (ACons _ _ h stl su) (absurd ANil))
      (let ((erased zs1) (unique dst3) (unique stl3) (erased p1)) (tail $ array-blit _ _ _ _ _ stl i1 dst j n q to))
      (values zs1 dst3 (at unique (su _ _ h stl3)) p1)))
  (let-match many j (Zero)
    ((Succ j1)
      (let-match unique dst (ACons _ _ dh dtl du) (absurd (ANil _) to))
      (let-match erased to (SpliceThere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceHere))
      (let ((erased zs1) (unique dtl3) (unique src3) (erased p1)) (tail $ array-blit _ _ _ _ _ src (Zero) dtl j1 n from q2))
      (values (Cons (Copy A) dh zs1) (at unique (du _ _ dh dtl3)) src3 (SpliceThere _ _ _ _ _ _ _ p1))))
  (let-match many n (Succ n1)
    ((Zero)
      (let-match erased from (SpliceNil _ _) (absurd SpliceHere) (absurd SpliceThere))
      (values ds dst src (SpliceNil _ _))))
  (let-match erased from (SpliceHere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique dst (ACons _ _ _ dtl du) (absurd (ANil _) to))
  (let-match erased to (SpliceHere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique src (ACons _ _ h stl su) (absurd ANil))
  (let-match unique h (MkCopy _ v))
  (let ((unique c)) (MkCopy _ v))
  (let ((unique du2)) (cell-write unique du (ACons (slot-of c) _)))
  (let ((erased zs1) (unique dtl3) (unique stl3) (erased p1)) (tail $ array-blit _ _ _ _ _ stl (Zero) dtl (Zero) n1 q q2))
  (values (Cons (Copy A) (MkCopy A v) zs1) (at unique (du2 _ _ c dtl3)) (at unique (su _ _ (MkCopy _ v) stl3))
          (SpliceHere _ _ _ _ _ _ _ p1)))

(def-fns _ $ (many extern array-blit-imm : (erased Type A) (erased (List (Copy A)) xs ds ys old)
    (subterm unique (Array _ xs) src) (many (Nat) i) (subterm unique (Array _ ds) dst) (many (Nat) j n)
    (erased (Splice _ xs i n ys xs) from) (erased (Splice _ ds j n old ds) to)
    (erased (ImmAll (Copy A) ys) iy) (erased (ImmAll (Copy A) old) io) ->
    (erased (List (Copy A)) zs) (unique (Array _ zs) r at dst) (unique src is s at src) (erased (Splice _ ds j n ys zs) p))
  (let-match many i (Zero)
    ((Succ i1)
      (let-match erased from (SpliceThere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceHere))
      (let-match unique src (ACons _ _ h stl su) (absurd ANil))
      (let ((erased zs1) (unique dst3) (unique stl3) (erased p1)) (tail $ array-blit-imm _ _ _ _ _ stl i1 dst j n q to iy io))
      (values zs1 dst3 (at unique (su _ _ h stl3)) p1)))
  (let-match many j (Zero)
    ((Succ j1)
      (let-match unique dst (ACons _ _ dh dtl du) (absurd (ANil _) to))
      (let-match erased to (SpliceThere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceHere))
      (let ((erased zs1) (unique dtl3) (unique src3) (erased p1)) (tail $ array-blit-imm _ _ _ _ _ src (Zero) dtl j1 n from q2 iy io))
      (values (Cons (Copy A) dh zs1) (at unique (du _ _ dh dtl3)) src3 (SpliceThere _ _ _ _ _ _ _ p1))))
  (let-match many n (Succ n1)
    ((Zero)
      (let-match erased from (SpliceNil _ _) (absurd SpliceHere) (absurd SpliceThere))
      (values ds dst src (SpliceNil _ _))))
  (let-match erased from (SpliceHere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique dst (ACons _ _ dh dtl du) (absurd (ANil _) to))
  (let-match erased to (SpliceHere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique src (ACons _ _ h stl su) (absurd ANil))
  (let-match unique h (MkCopy _ v))
  (let ((unique c)) (MkCopy _ v))
  (let-match erased iy (ImmAllCons _ _ _ ih iy1))
  (let-match erased io (ImmAllCons _ _ _ id io1))
  (let ((unique du2)) (cell-write unique du (ACons (imm (ImmPlaced _ _ id _ (place-at _ dh)) (ImmPlaced _ _ ih _ (place-at _ c))) (slot-of c) _)))
  (let ((erased zs1) (unique dtl3) (unique stl3) (erased p1)) (tail $ array-blit-imm _ _ _ _ _ stl (Zero) dtl (Zero) n1 q q2 iy1 io1))
  (values (Cons (Copy A) (MkCopy A v) zs1) (at unique (du2 _ _ c dtl3)) (at unique (su _ _ (MkCopy _ v) stl3))
          (SpliceHere _ _ _ _ _ _ _ p1)))

(def-fns _ $ (many extern array-blit-many : (erased Type A) (erased (List (Copy A)) xs ds ys old)
    (subterm many (Array _ xs) src) (many (Nat) i) (subterm unique (Array _ ds) dst) (many (Nat) j n)
    (erased (Splice _ xs i n ys xs) from) (erased (Splice _ ds j n old ds) to) ->
    (erased (List (Copy A)) zs) (unique (Array _ zs) r at dst) (erased (Splice _ ds j n ys zs) p))
  (let-match many i (Zero)
    ((Succ i1)
      (let-match erased from (SpliceThere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceHere))
      (let-match many src (ACons _ _ _ stl) (absurd ANil))
      (tail $ array-blit-many _ _ _ _ _ stl i1 dst j n q to)))
  (let-match many j (Zero)
    ((Succ j1)
      (let-match unique dst (ACons _ _ dh dtl du) (absurd (ANil _) to))
      (let-match erased to (SpliceThere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceHere))
      (let ((erased zs1) (unique dtl3) (erased p1)) (tail $ array-blit-many _ _ _ _ _ src (Zero) dtl j1 n from q2))
      (values (Cons (Copy A) dh zs1) (at unique (du _ _ dh dtl3)) (SpliceThere _ _ _ _ _ _ _ p1))))
  (let-match many n (Succ n1)
    ((Zero)
      (let-match erased from (SpliceNil _ _) (absurd SpliceHere) (absurd SpliceThere))
      (values ds dst (SpliceNil _ _))))
  (let-match erased from (SpliceHere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique dst (ACons _ _ _ dtl du) (absurd (ANil _) to))
  (let-match erased to (SpliceHere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceThere))
  (let-match many src (ACons _ _ h stl) (absurd ANil))
  (let-match many h (MkCopy _ v))
  (let ((unique c)) (MkCopy _ v))
  (let ((unique du2)) (cell-write unique du (ACons (slot-of c) _)))
  (let ((erased zs1) (unique dtl3) (erased p1)) (tail $ array-blit-many _ _ _ _ _ stl (Zero) dtl (Zero) n1 q q2))
  (values (Cons (Copy A) (MkCopy A v) zs1) (at unique (du2 _ _ c dtl3)) (SpliceHere _ _ _ _ _ _ _ p1)))

(def-fns _ $ (many extern array-blit-many-imm : (erased Type A) (erased (List (Copy A)) xs ds ys old)
    (subterm many (Array _ xs) src) (many (Nat) i) (subterm unique (Array _ ds) dst) (many (Nat) j n)
    (erased (Splice _ xs i n ys xs) from) (erased (Splice _ ds j n old ds) to)
    (erased (ImmAll (Copy A) ys) iy) (erased (ImmAll (Copy A) old) io) ->
    (erased (List (Copy A)) zs) (unique (Array _ zs) r at dst) (erased (Splice _ ds j n ys zs) p))
  (let-match many i (Zero)
    ((Succ i1)
      (let-match erased from (SpliceThere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceHere))
      (let-match many src (ACons _ _ _ stl) (absurd ANil))
      (tail $ array-blit-many-imm _ _ _ _ _ stl i1 dst j n q to iy io)))
  (let-match many j (Zero)
    ((Succ j1)
      (let-match unique dst (ACons _ _ dh dtl du) (absurd (ANil _) to))
      (let-match erased to (SpliceThere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceHere))
      (let ((erased zs1) (unique dtl3) (erased p1)) (tail $ array-blit-many-imm _ _ _ _ _ src (Zero) dtl j1 n from q2 iy io))
      (values (Cons (Copy A) dh zs1) (at unique (du _ _ dh dtl3)) (SpliceThere _ _ _ _ _ _ _ p1))))
  (let-match many n (Succ n1)
    ((Zero)
      (let-match erased from (SpliceNil _ _) (absurd SpliceHere) (absurd SpliceThere))
      (values ds dst (SpliceNil _ _))))
  (let-match erased from (SpliceHere _ _ _ _ _ _ _ q) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique dst (ACons _ _ dh dtl du) (absurd (ANil _) to))
  (let-match erased to (SpliceHere _ _ _ _ _ _ _ q2) (absurd SpliceNil) (absurd SpliceThere))
  (let-match many src (ACons _ _ h stl) (absurd ANil))
  (let-match many h (MkCopy _ v))
  (let ((unique c)) (MkCopy _ v))
  (let-match erased iy (ImmAllCons _ _ _ ih iy1))
  (let-match erased io (ImmAllCons _ _ _ id io1))
  (let ((unique du2)) (cell-write unique du (ACons (imm (ImmPlaced _ _ id _ (place-at _ dh)) (ImmPlaced _ _ ih _ (place-at _ c))) (slot-of c) _)))
  (let ((erased zs1) (unique dtl3) (erased p1)) (tail $ array-blit-many-imm _ _ _ _ _ stl (Zero) dtl (Zero) n1 q q2 iy1 io1))
  (values (Cons (Copy A) (MkCopy A v) zs1) (at unique (du2 _ _ c dtl3)) (SpliceHere _ _ _ _ _ _ _ p1)))

(def-adts $ (Pos : -> Type)
  enum
  (many NoPos : -> (Pos))
  (many MkPos : (many (String) file) (many (Nat) line) (many (Nat) col) -> (Pos)))

(def-adts $ (JMEq : (Type A) (A a) (Type B) (B b) -> Type)
  enum
  (many JMRefl : (erased Type A) (erased A a) -> (JMEq A a A a)))

(def-adts $ (ErasedOr : (Type P) -> Type)
  enum
  (many EONonErased : (erased Type P) (erased P p) -> (ErasedOr P))
  (erased EOErased : (erased Type P) -> (ErasedOr P)))

(def-opaque $ (Gensym : ((Nat) n) ((String) s) -> Type))
(def-opaque $ (MacroWorld : -> Type))

(def-prim $ (many gensym : (unique (MacroWorld) mw at vacant-slot) (many (String) s) ->
    (unique (MacroWorld) mw2 at mw) (many (Nat) n) (erased (Gensym n s) g)))

(def-prim $ (erased gensym-unique : (erased (Nat) n) (erased (String) s) (erased (String) t)
    (erased (Gensym n s) a) (erased (Gensym n t) b) ->
    (erased (JMEq (Gensym n s) a (Gensym n t) b) e)))

(def-adts $ (Mult : -> Type)
  enum
  (many MErased : -> (Mult))
  (many MMany : -> (Mult))
  (many MUnique : -> (Mult)))

(def-opaque $ (Settled : ((Mult) m) (Type T) (T t) -> Type))

(def-prim $ (many settled-type : (erased (Mult) m) (erased Type T) (erased T t) (many (Settled m T t) c) ->
    (many (Settled (MErased) Type T) h)))

(def-prim $ (many settled-erase : (erased (Mult) m) (erased Type T) (erased T t) (many (Settled m T t) c) ->
    (many (Settled (MErased) T t) h)))

(def-prim $ (many settled-eq : (erased (Mult) ma) (erased Type A) (erased A a)
    (erased (Mult) mb) (erased Type B) (erased B b)
    (unique (MacroWorld) mw at vacant-slot) (many (Settled ma A a) p) (many (Settled mb B b) q) ->
    (unique mw is mw2 at mw) (many (ErasedMaybe (JMEq A a B b)) r)))

(def-prim $ (many settled-mult : (erased (Mult) m) (erased Type T) (erased T t) (many (Settled m T t) c) ->
    (many m is r)))

(def-prim $ (many settled-value : (erased Type T) (erased T t) (many (Settled (MMany) T t) c) -> (many t is v)))

(def-prim $ (many intern-nat : (unique (MacroWorld) mw at vacant-slot) (many (Nat) n) ->
    (unique (MacroWorld) mw2 at mw) (many (Settled (MMany) (Nat) n) h)))

(def-prim $ (many intern-char : (unique (MacroWorld) mw at vacant-slot) (many (Char) c) ->
    (unique (MacroWorld) mw2 at mw) (many (Settled (MMany) (Char) c) h)))

(def-prim $ (many intern-string : (unique (MacroWorld) mw at vacant-slot) (many (String) s) ->
    (unique (MacroWorld) mw2 at mw) (many (Settled (MMany) (String) s) h)))

(def-prim $ (many mint-settled : (unique (MacroWorld) mw at vacant-slot) (erased Type T) (many (Settled (MErased) Type T) th) (many T v) ->
    (unique (MacroWorld) mw2 at mw) (many (Settled (MMany) T v) h)))

(def-prim $ (many mint-settled-erased : (unique (MacroWorld) mw at vacant-slot) (erased Type T) (many (Settled (MErased) Type T) th) (erased T v) ->
    (unique (MacroWorld) mw2 at mw) (many (Settled (MErased) T v) h)))

(def-adts $ (Symbol : -> Type)
  enum
  (many SName : (many (String) s) -> (Symbol))
  (many SGen : (many (Nat) n) (many (String) s) (erased (Gensym n s) g) -> (Symbol)))

(def-fns _ $ (many symbol-eq : (many (Symbol) x) (many (Symbol) y) -> (many (ErasedMaybe (Eq (Symbol) x y)) r))
  (match many x _
    ((SName s)
      (let-match many y (SName t) (else (ENone _)))
      (match many (str-cmp s t) _ ((CEq _ _ _) (ESome _ $ Refl _ _)) (else (ENone _))))
    ((SGen n s g)
      (let-match many y (SGen m t h) (else (ENone _)))
      (let-match many (nat-cmp n m) (CEq _ _ _) (else (ENone _)))
      (let-match erased (gensym-unique n s t g h) (JMRefl _ _))
      (ESome _ $ Refl _ _))))

(def-prim $ (many slot-eq : (many (Slot) a) (many (Slot) b) -> (many (ErasedMaybe (Eq (Slot) a b)) r)))

(def-adts $ (NthLast : (Type A) ((List A) xs) ((Nat) i) (A x) -> Type)
  enum
  (many NthLastHere : (erased Type A) (erased A x) (erased (List A) xs) (erased (Nat) n) (erased (Length A xs n) p)
     -> (NthLast A (Cons A x xs) n x))
  (many NthLastThere : (erased Type A) (erased A y) (erased (List A) xs) (erased (Nat) i) (erased A x)
     (erased (NthLast A xs i x) p) -> (NthLast A (Cons A y xs) i x)))

(def-adts $ (Vacated : (Type A) ((List (MaybeUninit (USlotItem A))) ys) ((List (MaybeUninit (USlotItem A))) us) -> Type)
  enum
  (many VacatedNil : (erased Type A) -> (Vacated A (Nil (MaybeUninit (USlotItem A))) (Nil (MaybeUninit (USlotItem A)))))
  (many VacatedInit : (erased Type A) (erased (Slot) s) (erased A v) (erased (Placed s A v) p)
     (erased (Placed s (USlotItem A) (MkUSlotItem A s v p)) q)
     (erased (List (MaybeUninit (USlotItem A))) ys us) (erased (Vacated A ys us) r)
     -> (Vacated A (Cons (MaybeUninit (USlotItem A)) (Init (USlotItem A) (MkUSlotItem A s v p)) ys)
                   (Cons (MaybeUninit (USlotItem A)) (Stale (USlotItem A) s (MkUSlotItem A s v p) q) us)))
  (many VacatedVacant : (erased Type A)
     (erased (List (MaybeUninit (USlotItem A))) ys us) (erased (Vacated A ys us) r)
     -> (Vacated A (Cons (MaybeUninit (USlotItem A)) (Vacant (USlotItem A) vacant-slot) ys)
                   (Cons (MaybeUninit (USlotItem A)) (Vacant (USlotItem A) vacant-slot) us)))
  (many VacatedStale : (erased Type A) (erased (Slot) s) (erased (USlotItem A) w) (erased (Placed s (USlotItem A) w) q)
     (erased (List (MaybeUninit (USlotItem A))) ys us) (erased (Vacated A ys us) r)
     -> (Vacated A (Cons (MaybeUninit (USlotItem A)) (Stale (USlotItem A) s w q) ys)
                   (Cons (MaybeUninit (USlotItem A)) (Stale (USlotItem A) s w q) us))))

(def-fns _ $ (many extern array-move : (erased Type A) (erased (List (MaybeUninit (USlotItem A))) xs ds ys old)
    (subterm unique (Array _ xs) src) (many (Nat) i) (subterm unique (Array _ ds) dst) (many (Nat) j n)
    (erased (Splice _ xs i n ys xs) from) (erased (Splice _ ds j n old ds) to) ->
    (erased (List (MaybeUninit (USlotItem A))) zs us ws) (unique (Array _ zs) r at dst) (unique (Array _ ws) s at src)
    (erased (Splice _ ds j n ys zs) p) (erased (Splice _ xs i n us ws) q) (erased (Vacated _ ys us) v))
  (let-match many i (Zero)
    ((Succ i1)
      (let-match erased from (SpliceThere _ _ _ _ _ _ _ f1) (absurd SpliceNil) (absurd SpliceHere))
      (let-match unique src (ACons _ _ h stl su) (absurd ANil))
      (let ((erased zs1) (erased us1) (erased ws1) (unique dst3) (unique stl3) (erased p1) (erased q1) (erased v1))
        (tail $ array-move _ _ _ _ _ stl i1 dst j n f1 to))
      (values zs1 us1 (Cons _ h ws1) dst3 (at unique (su _ _ h stl3)) p1 (SpliceThere _ _ _ _ _ _ _ q1) v1)))
  (let-match many j (Zero)
    ((Succ j1)
      (let-match unique dst (ACons _ _ dh dtl du) (absurd (ANil _) to))
      (let-match erased to (SpliceThere _ _ _ _ _ _ _ t1) (absurd SpliceNil) (absurd SpliceHere))
      (let ((erased zs1) (erased us1) (erased ws1) (unique dtl3) (unique src3) (erased p1) (erased q1) (erased v1))
        (tail $ array-move _ _ _ _ _ src (Zero) dtl j1 n from t1))
      (values (Cons _ dh zs1) us1 ws1 (at unique (du _ _ dh dtl3)) src3 (SpliceThere _ _ _ _ _ _ _ p1) q1 v1)))
  (let-match many n (Succ n1)
    ((Zero)
      (let-match erased from (SpliceNil _ _) (absurd SpliceHere) (absurd SpliceThere))
      (values ds (Nil _) xs dst src (SpliceNil _ _) (SpliceNil _ _) (VacatedNil _))))
  (let-match erased from (SpliceHere _ _ _ _ _ ys1 _ f1) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique dst (ACons _ _ _ dtl du) (absurd (ANil _) to))
  (let-match erased to (SpliceHere _ _ _ _ _ _ _ t1) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique src (ACons _ _ h stl su) (absurd ANil))
  (let ((unique h2) (unique left) (erased pl)) (pluck-split _ h))
  (let ((unique du2)) (cell-write unique du (ACons (slot-of h2) _)))
  (let ((erased zs1) (erased us1) (erased ws1) (unique dtl3) (unique stl3) (erased p1) (erased q1) (erased v1))
    (tail $ array-move _ _ _ _ _ stl (Zero) dtl (Zero) n1 f1 t1))
  (let ((erased (Vacated A (Cons _ h ys1) (Cons _ left us1)) v))
    (match erased pl _
      ((PluckInit _ _ _ q)
        (let-match erased h2 (Init _ it))
        (let-match erased it (MkUSlotItem _ _ _ pi))
        (let-match erased (placed-slot _ _ _ pi) (Refl _ _))
        (VacatedInit _ _ _ pi q _ _ v1))
      ((PluckVacant _) (VacatedVacant _ _ _ v1))
      ((PluckStale _ s w q) (VacatedStale _ s w q _ _ v1))))
  (values (Cons _ h2 zs1) (Cons _ left us1) (Cons _ left ws1)
          (at unique (du2 _ _ h2 dtl3)) (at unique (su _ _ left stl3))
          (SpliceHere _ _ _ _ _ _ _ p1) (SpliceHere _ _ _ _ _ _ _ q1) v))

(def-fns _ $ (many extern array-move-imm : (erased Type A) (erased (List (MaybeUninit (USlotItem A))) xs ds ys old)
    (subterm unique (Array _ xs) src) (many (Nat) i) (subterm unique (Array _ ds) dst) (many (Nat) j n)
    (erased (Splice _ xs i n ys xs) from) (erased (Splice _ ds j n old ds) to)
    (erased (ImmAll (MaybeUninit (USlotItem A)) ys) iy) (erased (ImmAll (MaybeUninit (USlotItem A)) old) io) ->
    (erased (List (MaybeUninit (USlotItem A))) zs us ws) (unique (Array _ zs) r at dst) (unique (Array _ ws) s at src)
    (erased (Splice _ ds j n ys zs) p) (erased (Splice _ xs i n us ws) q) (erased (Vacated _ ys us) v))
  (let-match many i (Zero)
    ((Succ i1)
      (let-match erased from (SpliceThere _ _ _ _ _ _ _ f1) (absurd SpliceNil) (absurd SpliceHere))
      (let-match unique src (ACons _ _ h stl su) (absurd ANil))
      (let ((erased zs1) (erased us1) (erased ws1) (unique dst3) (unique stl3) (erased p1) (erased q1) (erased v1))
        (tail $ array-move-imm _ _ _ _ _ stl i1 dst j n f1 to iy io))
      (values zs1 us1 (Cons _ h ws1) dst3 (at unique (su _ _ h stl3)) p1 (SpliceThere _ _ _ _ _ _ _ q1) v1)))
  (let-match many j (Zero)
    ((Succ j1)
      (let-match unique dst (ACons _ _ dh dtl du) (absurd (ANil _) to))
      (let-match erased to (SpliceThere _ _ _ _ _ _ _ t1) (absurd SpliceNil) (absurd SpliceHere))
      (let ((erased zs1) (erased us1) (erased ws1) (unique dtl3) (unique src3) (erased p1) (erased q1) (erased v1))
        (tail $ array-move-imm _ _ _ _ _ src (Zero) dtl j1 n from t1 iy io))
      (values (Cons _ dh zs1) us1 ws1 (at unique (du _ _ dh dtl3)) src3 (SpliceThere _ _ _ _ _ _ _ p1) q1 v1)))
  (let-match many n (Succ n1)
    ((Zero)
      (let-match erased from (SpliceNil _ _) (absurd SpliceHere) (absurd SpliceThere))
      (values ds (Nil _) xs dst src (SpliceNil _ _) (SpliceNil _ _) (VacatedNil _))))
  (let-match erased from (SpliceHere _ _ _ _ _ ys1 _ f1) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique dst (ACons _ _ dh dtl du) (absurd (ANil _) to))
  (let-match erased to (SpliceHere _ _ _ _ _ _ _ t1) (absurd SpliceNil) (absurd SpliceThere))
  (let-match unique src (ACons _ _ h stl su) (absurd ANil))
  (let-match erased iy (ImmAllCons _ _ _ ih iy1))
  (let-match erased io (ImmAllCons _ _ _ id io1))
  (let ((unique h2) (unique left) (erased pl)) (pluck-split _ h))
  (let ((unique du2)) (cell-write unique du (ACons (imm (ImmPlaced _ _ id _ (place-at _ dh)) (ImmPlaced _ _ ih _ (place-at _ h2))) (slot-of h2) _)))
  (let ((erased zs1) (erased us1) (erased ws1) (unique dtl3) (unique stl3) (erased p1) (erased q1) (erased v1))
    (tail $ array-move-imm _ _ _ _ _ stl (Zero) dtl (Zero) n1 f1 t1 iy1 io1))
  (let ((erased (Vacated A (Cons _ h ys1) (Cons _ left us1)) v))
    (match erased pl _
      ((PluckInit _ _ _ q)
        (let-match erased h2 (Init _ it))
        (let-match erased it (MkUSlotItem _ _ _ pi))
        (let-match erased (placed-slot _ _ _ pi) (Refl _ _))
        (VacatedInit _ _ _ pi q _ _ v1))
      ((PluckVacant _) (VacatedVacant _ _ _ v1))
      ((PluckStale _ s w q) (VacatedStale _ s w q _ _ v1))))
  (values (Cons _ h2 zs1) (Cons _ left us1) (Cons _ left ws1)
          (at unique (du2 _ _ h2 dtl3)) (at unique (su _ _ left stl3))
          (SpliceHere _ _ _ _ _ _ _ p1) (SpliceHere _ _ _ _ _ _ _ q1) v))

(def-adts $ (SlotFind : (Type A) ((List (SlotItem A)) xs) ((Slot) s) (Type U) (U u) -> Type)
  enum
  (many SlotFound : (erased Type A) (erased (List (SlotItem A)) xs) (erased (Slot) s) (erased A v) (erased (Placed s A v) p)
     (many (Nat) i) (erased (NthLast (SlotItem A) xs i (MkSlotItem A s v p)) nl) -> (SlotFind A xs s A v))
  (many SlotMissing : (erased Type A) (erased (List (SlotItem A)) xs) (erased (Slot) s) -> (SlotFind A xs s (Slot) s)))

(def-adts $ (SlotIntern : (Type A) ((List (SlotItem A)) xs) ((Slot) s) ((List (SlotItem A)) ys) -> Type)
  enum
  (many SlotExisting : (erased Type A) (erased (List (SlotItem A)) xs) (erased (Slot) s) (erased A v) (erased (Placed s A v) p)
     (many (Nat) i) (erased (NthLast (SlotItem A) xs i (MkSlotItem A s v p)) nl) -> (SlotIntern A xs s xs))
  (many SlotAdded : (erased Type A) (erased (List (SlotItem A)) xs) (erased (Slot) s) (erased A v) (erased (Placed s A v) p)
     (many (Nat) i) (erased (Length (SlotItem A) xs i) n) -> (SlotIntern A xs s (Cons (SlotItem A) (MkSlotItem A s v p) xs))))

(def-fns _ $ (many list-count-from : (erased Type A) (subterm many (List A) xs) (many (Nat) j) ->
    (many (Nat) n) (erased (Nat) l) (erased (Length A xs l) p) (erased (Add j l n) s))
  (let-match many xs (Cons _ x rest) ((Nil _) (values j (Zero) (LengthNil _) (add-zero-right j))))
  (let ((many n) (erased l1) (erased p1) (erased s1)) (tail $ list-count-from _ rest (Succ j)))
  (values n (Succ l1) (LengthCons _ x rest l1 p1) (add-unshift j l1 n s1)))

(def-fns _ $ (many list-count : (erased Type A) (subterm many (List A) xs) -> (many (Nat) n) (erased (Length A xs n) p))
  (let ((many n) (erased _) (erased p) (erased s)) (list-count-from _ xs (Zero)))
  (let-match erased s (AddZero _))
  (values n p))

(def-fns _ $ (erased nthlast-lift : (erased Type A) (erased (List A) st rest xs) (subterm erased (LRevOnto A st rest xs) h)
    (erased (Nat) i) (erased A x) (erased (NthLast A rest i x) p) -> (erased (NthLast A xs i x) q))
  (let-match erased h (LRevCons _ y st1 _ _ h1) ((LRevNil _ _) p))
  (nthlast-lift A st1 (Cons A y rest) xs h1 i x (NthLastThere _ y rest i x p)))

(def-fns _ $ (many slot-search-from : (erased Type A) (subterm many (List (SlotItem A)) rest) (many (Slot) s)
    (erased (List (SlotItem A)) st xs) (erased (LRevOnto (SlotItem A) st rest xs) h) ->
    (erased Type U) (many U x at s) (many (SlotFind A xs s U x) r))
  (slot-self s)
  (let-match many rest (Cons _ it rest1) ((Nil _) (values (Slot) s (SlotMissing _ _ s))))
  (let-match many it (MkSlotItem _ _ v p))
  (let-match many (slot-eq (slot-of p) s) (ENone _)
    ((ESome _ e)
      (let-match erased e (Refl _ _))
      (let-match erased (placed-slot _ _ _ p) (Refl _ _))
      (let ((many n) (erased q)) (list-count _ rest1))
      (values A (unplace-at-many _ _ _ p) (SlotFound _ _ s v p n (nthlast-lift _ st rest xs h n _ (NthLastHere _ _ _ n q))))))
  (tail $ slot-search-from _ rest1 s (Cons _ it st) xs (LRevCons _ _ st rest1 xs h)))

(def-fns _ $ (many slot-search : (erased Type A) (subterm many (List (SlotItem A)) xs) (many (Slot) s) ->
    (erased Type U) (many U x at s) (many (SlotFind A xs s U x) r))
  (tail $ slot-search-from _ xs s (Nil _) xs (LRevNil _ xs)))

(def-adts $ (Slots : (Type A) ((List (SlotItem A)) xs) -> Type)
  enum extern
  (many MkSlots : (erased Type A) (many (List (SlotItem A)) xs) -> (Slots A xs)))

;! warn MkSlots builds a `Slots` through its model, O(n); start one with `slots-new`
;! warn Slots copies the whole table out, O(n); use `slots-find`, `slots-intern` or `slots-length`

(def-fns _ $ (many extern slots-new : (erased Type A) -> (unique (Slots A (Nil (SlotItem A))) l))
  (MkSlots _ (Nil _)))

(def-fns _ $ (many extern slots-find : (erased Type A) (erased (List (SlotItem A)) xs) (unique (Slots A xs) l) (many (Slot) s) ->
    (erased Type U) (many U x at s) (many (SlotFind A xs s U x) r) (unique l is l2 at l))
  (let-match unique l (MkSlots _ ls u))
  (let ((erased U) (many x) (many r)) (slot-search _ ls s))
  (values U x r (at unique (u _ ls))))

(def-fns _ $ (many extern slots-intern : (erased Type A) (erased (List (SlotItem A)) xs) (unique (Slots A xs) l)
    (erased (Slot) s) (erased A v) (many (Placed s A v) p) ->
    (erased (List (SlotItem A)) ys) (many (SlotIntern A xs s ys) r) (unique (Slots A ys) l2 at l))
  (let-match unique l (MkSlots _ ls u))
  (let-match erased (placed-slot _ _ _ p) (Refl _ _))
  (let ((erased _) (many _) (many f)) (slot-search _ ls (slot-of p)))
  (let-match many f (SlotMissing _ _ _) ((SlotFound _ _ _ w q i nl) (values ls (SlotExisting _ _ _ w q i nl) (at unique (u _ ls)))))
  (let ((many n) (erased q)) (list-count _ ls))
  (let ((many ys)) (Cons _ (MkSlotItem _ _ _ p) ls))
  (values ys (SlotAdded _ _ _ _ p n q) (u _ ys)))

(def-fns _ $ (many extern slots-length : (erased Type A) (erased (List (SlotItem A)) xs) (unique (Slots A xs) l) ->
    (many (Nat) n) (erased (Length (SlotItem A) xs n) p) (unique l is l2 at l))
  (let-match unique l (MkSlots _ ls u))
  (let ((many n) (erased p)) (list-count _ ls))
  (values n p (at unique (u _ ls))))

(def-adts $ (Resolution : -> Type)
  enum
  (many RSettled : (erased (Mult) m) (erased Type T) (erased T t) (many (Settled m T t) h) -> (Resolution))
  (many RHypothetical : -> (Resolution))
  (many RUnbound : -> (Resolution)))

(def-prim $ (many resolve : (unique (MacroWorld) mw at vacant-slot) (many (Symbol) s) ->
    (unique mw is mw2 at mw) (many (Resolution) r)))

(def-prim $ (many read-file : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (String) path) ->
    (unique (MacroWorld) mw2 at mw) (many (Result (String)) r)))

(def-adts $ (Raw : -> Type)
  enum extern
  (many RawSymbol : (many (Pos) pos) (many (Symbol) s) -> (Raw))
  (many RawWild : (many (Pos) pos) -> (Raw))
  (many RawList : (many (Pos) pos) (many (List $ Raw) items) -> (Raw))
  (many RawSettled : (many (Pos) pos) (erased (Mult) m) (erased Type A) (erased A a) (many (Settled m A a) c) -> (Raw)))

(def-adts $ (Macro : -> Type)
  enum newtype
  (many MkMacro : (erased (Level) L)
     (many (Fn L (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) args) ->
               (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out)) f)
     -> (Macro)))

(def-fns _ $ (many extern at nat-same : (subterm many (Nat) a) (many (Nat) b at a) ->
    (many (ErasedOr (Eq (Nat) a b)) r at vacant-slot))
  (match many a _
    ((Zero u1)
      (let-match many b (Succ _ u2) ((Zero) (EONonErased _ (Refl (Nat) a))))
      (let ((many s)) (cell-same u1 u2))
      (match many s (at (((ErasedOr (Eq (Nat) a b)) r at vacant-slot)))
        (absurd (EONonErased _ j) j)
        ((EOErased _) (EOErased _))))
    ((Succ a1 u1)
      (match many b _
        ((Succ b1 u2)
          (let ((many s)) (cell-same u1 u2))
          (let-match many s (EONonErased _ j) ((EOErased _) (EOErased _)))
          (let-match erased j (JMRefl _ _))
          (let ((many e)) (nat-same a1 b1))
          (let-match many e (EONonErased _ ea) ((EOErased _) (EOErased _)))
          (let-match erased ea (Refl _ _))
          (EONonErased _ (Refl (Nat) a)))
        ((Zero u2)
          (let ((many s)) (cell-same u1 u2))
          (match many s (at (((ErasedOr (Eq (Nat) a b)) r at vacant-slot)))
            (absurd (EONonErased _ j) j)
            ((EOErased _) (EOErased _))))))))

(def-fns _ $ (many at u8-same : (subterm many (U8) a) (many (U8) b at a) ->
    (many (ErasedOr (Eq (U8) a b)) r at vacant-slot))
  (let-match many a (MkU8 na pa))
  (let-match many b (MkU8 nb pb))
  (let ((many e)) (nat-same na nb))
  (let-match many e (EONonErased _ en) ((EOErased _) (EOErased _)))
  (let-match erased en (Refl _ _))
  (let-match erased (lt-unique na u8-modulus pa pb) (Refl _ _))
  (EONonErased _ (Refl (U8) a)))

(def-fns _ $ (many at char-same : (subterm many (Char) a) (many (Char) b at a) ->
    (many (ErasedOr (Eq (Char) a b)) r at vacant-slot))
  (let-match many a (MkChar ua))
  (let-match many b (MkChar ub))
  (let ((many e)) (u8-same ua ub))
  (let-match many e (EONonErased _ eu) ((EOErased _) (EOErased _)))
  (let-match erased eu (Refl _ _))
  (EONonErased _ (Refl (Char) a)))

(def-fns _ $ (many extern at string-same : (subterm many (String) a) (many (String) b at a) ->
    (many (ErasedOr (Eq (String) a b)) r at vacant-slot))
  (match many a _
    ((SNil u1)
      (let-match many b (SCons _ _ u2) ((SNil) (EONonErased _ (Refl (String) a))))
      (let ((many s)) (cell-same u1 u2))
      (match many s (at (((ErasedOr (Eq (String) a b)) r at vacant-slot)))
        (absurd (EONonErased _ j) j)
        ((EOErased _) (EOErased _))))
    ((SCons c1 r1 u1)
      (match many b _
        ((SCons c2 r2 u2)
          (let ((many s)) (cell-same u1 u2))
          (let-match many s (EONonErased _ j) ((EOErased _) (EOErased _)))
          (let-match erased j (JMRefl _ _))
          (let ((many ec)) (char-same c1 c2))
          (let-match many ec (EONonErased _ pc) ((EOErased _) (EOErased _)))
          (let-match erased pc (Refl _ _))
          (let ((many er)) (string-same r1 r2))
          (let-match many er (EONonErased _ pr) ((EOErased _) (EOErased _)))
          (let-match erased pr (Refl _ _))
          (EONonErased _ (Refl (String) a)))
        ((SNil u2)
          (let ((many s)) (cell-same u1 u2))
          (match many s (at (((ErasedOr (Eq (String) a b)) r at vacant-slot)))
            (absurd (EONonErased _ j) j)
            ((EOErased _) (EOErased _))))))))

(def-fns _ $ (many extern at bytes-same : (erased (List (U8)) xs) (erased (List (U8)) ys)
    (subterm many (Bytes xs) a) (many (Bytes ys) b at a) ->
    (many (ErasedOr (JMEq (Bytes xs) a (Bytes ys) b)) r at vacant-slot))
  (match many a _
    ((BNil u1)
      (let-match many b (BCons _ _ _ u2) ((BNil) (EONonErased _ (JMRefl (Bytes xs) a))))
      (let ((many s)) (cell-same u1 u2))
      (match many s (at (((ErasedOr (JMEq (Bytes xs) a (Bytes ys) b)) r at vacant-slot)))
        (absurd (EONonErased _ j) j)
        ((EOErased _) (EOErased _))))
    ((BCons xs1 h1 r1 u1)
      (match many b _
        ((BCons ys1 h2 r2 u2)
          (let ((many s)) (cell-same u1 u2))
          (let-match many s (EONonErased _ j) ((EOErased _) (EOErased _)))
          (let-match erased j (JMRefl _ _))
          (let ((many eh)) (u8-same h1 h2))
          (let-match many eh (EONonErased _ ph) ((EOErased _) (EOErased _)))
          (let-match erased ph (Refl _ _))
          (let ((many er)) (bytes-same xs1 ys1 r1 r2))
          (let-match many er (EONonErased _ pr) ((EOErased _) (EOErased _)))
          (let-match erased pr (JMRefl _ _))
          (EONonErased _ (JMRefl (Bytes xs) a)))
        ((BNil u2)
          (let ((many s)) (cell-same u1 u2))
          (match many s (at (((ErasedOr (JMEq (Bytes xs) a (Bytes ys) b)) r at vacant-slot)))
            (absurd (EONonErased _ j) j)
            ((EOErased _) (EOErased _))))))))

(def-fns _ $ (many array-same-factory : (erased (Level) M) ->
    (erased (Level) L)
    (many (Fn L (erased Type A)
              (many (Fn M (subterm many A x) (many A y at x) -> (many (ErasedOr (Eq A x y)) r at vacant-slot)) eq)
              (erased (AtFn _ eq) eq-at)
              (erased (List A) xs) (erased (List A) ys) (subterm many (Array A xs) a) (many (Array A ys) b at a) ->
              (many (ErasedOr (JMEq (Array A xs) a (Array A ys) b)) r at vacant-slot))
          same)
    (erased (AtFn _ same) same-at))
  (def-fns _ $ (many extern at array-same : (erased Type A)
      (many (Fn M (subterm many A x) (many A y at x) -> (many (ErasedOr (Eq A x y)) r at vacant-slot)) eq)
      (erased (AtFn _ eq) eq-at)
      (erased (List A) xs) (erased (List A) ys) (subterm many (Array A xs) a) (many (Array A ys) b at a) ->
      (many (ErasedOr (JMEq (Array A xs) a (Array A ys) b)) r at vacant-slot))
    (open-at-fn eq-at)
    (match many a _
      ((ANil _ u1)
        (let-match many b (ACons _ _ _ _ u2) ((ANil _) (EONonErased _ (JMRefl (Array A xs) a))))
        (let ((many s)) (cell-same u1 u2))
        (match many s (at (((ErasedOr (JMEq (Array A xs) a (Array A ys) b)) r at vacant-slot)))
          (absurd (EONonErased _ j) j)
          ((EOErased _) (EOErased _))))
      ((ACons _ xs1 h1 r1 u1)
        (match many b _
          ((ACons _ ys1 h2 r2 u2)
            (let ((many s)) (cell-same u1 u2))
            (let-match many s (EONonErased _ j) ((EOErased _) (EOErased _)))
            (let-match erased j (JMRefl _ _))
            (let ((many eh)) (eq h1 h2))
            (let-match many eh (EONonErased _ ph) ((EOErased _) (EOErased _)))
            (let-match erased ph (Refl _ _))
            (let ((many er)) (array-same A eq eq-at xs1 ys1 r1 r2))
            (let-match many er (EONonErased _ pr) ((EOErased _) (EOErased _)))
            (let-match erased pr (JMRefl _ _))
            (EONonErased _ (JMRefl (Array A xs) a)))
          ((ANil _ u2)
            (let ((many s)) (cell-same u1 u2))
            (match many s (at (((ErasedOr (JMEq (Array A xs) a (Array A ys) b)) r at vacant-slot)))
              (absurd (EONonErased _ j) j)
              ((EOErased _) (EOErased _))))))))
  (values (level-of array-same) array-same (at-fn-of array-same)))

(def-fns _ $ (erased double-unique :
    (erased (Nat) a) (erased (Nat) b) (subterm erased (Double a b) p) (erased (Double a b) q) ->
    (erased (Eq (Double a b) p q) e))
  (let-match erased p (DS a1 b1 p1) ((D0) (match erased q _ ((D0) (Refl (Double a b) p)) (absurd DS))))
  (let-match erased q (DS _ _ q1) (absurd D0))
  (let ((erased ih)) (double-unique a1 b1 p1 q1))
  (match erased ih _ ((Refl _ _) (Refl (Double a b) p))))

(def-fns _ $ (many extern at half-same : (erased (Nat) n) (erased (Nat) k)
    (subterm many (Half n) a) (many (Half k) b at a) ->
    (many (ErasedOr (JMEq (Half n) a (Half k) b)) r at vacant-slot))
  (match many a _
    ((HZ u1)
      (match many b _
        ((HZ) (EONonErased _ (JMRefl (Half n) a)))
        ((H1 _ _ _ u2)
          (let ((many s)) (cell-same u1 u2))
          (match many s (at (((ErasedOr (JMEq (Half n) a (Half k) b)) r at vacant-slot)))
            (absurd (EONonErased _ j) j)
            ((EOErased _) (EOErased _))))
        ((H2 _ _ _ u2)
          (let ((many s)) (cell-same u1 u2))
          (match many s (at (((ErasedOr (JMEq (Half n) a (Half k) b)) r at vacant-slot)))
            (absurd (EONonErased _ j) j)
            ((EOErased _) (EOErased _))))))
    ((H1 m1 d1 dd1 u1)
      (match many b _
        ((H1 m2 d2 dd2 u2)
          (let ((many s)) (cell-same u1 u2))
          (let-match many s (EONonErased _ j) ((EOErased _) (EOErased _)))
          (let-match erased j (JMRefl _ _))
          (let ((many em)) (nat-same m1 m2))
          (let-match many em (EONonErased _ pm) ((EOErased _) (EOErased _)))
          (let-match erased pm (Refl _ _))
          (let-match erased (double-fn m1 d1 d2 dd1 dd2) (Refl _ _))
          (let-match erased (double-unique m1 d1 dd1 dd2) (Refl _ _))
          (EONonErased _ (JMRefl (Half n) a)))
        ((HZ u2)
          (let ((many s)) (cell-same u1 u2))
          (match many s (at (((ErasedOr (JMEq (Half n) a (Half k) b)) r at vacant-slot)))
            (absurd (EONonErased _ j) j)
            ((EOErased _) (EOErased _))))
        ((H2 _ _ _ u2)
          (let ((many s)) (cell-same u1 u2))
          (match many s (at (((ErasedOr (JMEq (Half n) a (Half k) b)) r at vacant-slot)))
            (absurd (EONonErased _ j) j)
            ((EOErased _) (EOErased _))))))
    ((H2 m1 d1 dd1 u1)
      (match many b _
        ((H2 m2 d2 dd2 u2)
          (let ((many s)) (cell-same u1 u2))
          (let-match many s (EONonErased _ j) ((EOErased _) (EOErased _)))
          (let-match erased j (JMRefl _ _))
          (let ((many em)) (nat-same m1 m2))
          (let-match many em (EONonErased _ pm) ((EOErased _) (EOErased _)))
          (let-match erased pm (Refl _ _))
          (let-match erased (double-fn m1 d1 d2 dd1 dd2) (Refl _ _))
          (let-match erased (double-unique m1 d1 dd1 dd2) (Refl _ _))
          (EONonErased _ (JMRefl (Half n) a)))
        ((HZ u2)
          (let ((many s)) (cell-same u1 u2))
          (match many s (at (((ErasedOr (JMEq (Half n) a (Half k) b)) r at vacant-slot)))
            (absurd (EONonErased _ j) j)
            ((EOErased _) (EOErased _))))
        ((H1 _ _ _ u2)
          (let ((many s)) (cell-same u1 u2))
          (match many s (at (((ErasedOr (JMEq (Half n) a (Half k) b)) r at vacant-slot)))
            (absurd (EONonErased _ j) j)
            ((EOErased _) (EOErased _))))))))

(let ((many unary) (many prove-literal-lt))
  (let ((erased nat-type)) (Nat))
  (let ((erased char-type)) (Char))
  (def-adts $ (Const : -> Type)
    enum
    (many MkConst : (erased (Nat) n) (many (Settled (MMany) (Nat) n) h) -> (Const)))
  (def-fns _ $ (many raw : (many (Pos) p) (erased (Mult) m) (erased Type T) (erased T t) (many (Settled m T t) h) -> (many (Raw) r))
    (RawSettled p _ _ _ h))
  (def-fns _ $ (many app : (many (Pos) p) (many (Raw) f) (many (List $ Raw) xs) -> (many (Raw) r))
    (RawList p $ Cons _ f xs))
  (def-fns _ $ (many fail : (unique (MacroWorld) mw at vacant-slot) (many (Pos) p) (many (String) s) ->
      (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
    (let ((unique mw1) (many h)) (intern-string mw s))
    (values mw1 $ Cons _ (app p (raw p _ _ _ (settled-of many compile-error)) $ Cons _ (raw p _ _ _ h) $ Nil _) $ Nil _))
  (def-fns _ $ (many constant : (unique (MacroWorld) mw at vacant-slot) (many (Raw) r) -> (unique (MacroWorld) mw2 at mw) (many (Maybe (Const)) c))
    (let ((unique mw0) (many res)) (match many r (((MacroWorld) w at mw) ((Resolution) _))
      ((RawSettled _ _ _ _ c) (values mw (RSettled _ _ _ c)))
      ((RawSymbol _ s) (resolve mw s))
      (else (values mw (RUnbound)))))
    (let-match many res (RSettled _ _ _ c) (else (values mw0 (None _))))
    (let-match many (settled-mult _ _ _ c) (MMany) (else (values mw0 (None _))))
    (let ((unique mw1) (many en)) (settled-eq _ _ _ _ _ _ mw0 (settled-type _ _ _ c) (settled-of erased nat-type)))
    (let-match many en (ENone _) ((ESome _ j) (let-match erased j (JMRefl _ _)) (values mw1 (Some _ $ MkConst _ c))))
    (let ((unique mw2) (many ec)) (settled-eq _ _ _ _ _ _ mw1 (settled-type _ _ _ c) (settled-of erased char-type)))
    (let-match many ec (ESome _ j) ((ENone _) (values mw2 (None _))))
    (let-match erased j (JMRefl _ _))
    (let-match many (settled-value _ _ c) (MkChar u))
    (let-match many u (MkU8 n _))
    (let ((unique mw3) (many h)) (intern-nat mw2 n))
    (values mw3 (Some _ $ MkConst _ h)))
  (def-fns _ $ (many constants-from : (unique (MacroWorld) mw at vacant-slot) (subterm many (List $ Raw) rs) (many (List $ Const) acc) ->
      (unique (MacroWorld) mw2 at mw) (many (Maybe $ List $ Const) cs))
    (let-match many rs (Cons _ r rest)
      ((Nil _) (let ((many xs) (erased _)) (list-reverse _ acc)) (values mw (Some _ xs))))
    (let ((unique mw1) (many c)) (constant mw r))
    (let-match many c (Some _ x) ((None _) (values mw1 (None _))))
    (tail $ constants-from mw1 rest (Cons _ x acc)))
  (def-fns _ $ (many constants : (unique (MacroWorld) mw at vacant-slot) (subterm many (List $ Raw) rs) ->
      (unique (MacroWorld) mw2 at mw) (many (Maybe $ List $ Const) cs))
    (tail $ constants-from mw rs (Nil _)))
  (def-fns _ $ (many succs : (unique (MacroWorld) mw at vacant-slot) (subterm many (Nat) k) (erased (Nat) n) (many (Settled (MMany) (Nat) n) h) ->
      (unique (MacroWorld) mw2 at mw) (many (Maybe (Const)) r))
    (let-match many k (Succ k1) ((Zero) (values mw (Some _ $ MkConst _ h))))
    (let ((unique mw1) (many r)) (settled-val-apply mw (settled-of many Succ) h))
    (let-match many r (Some _ h1) ((None _) (values mw1 (None _))))
    (tail $ succs mw1 k1 _ h1))
  (def-fns _ $ (many unary-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) args) ->
      (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
    (let ((many usage)) "`unary` takes one or two constants of type `Nat` or `Char`")
    (let ((unique mw1) (many cs)) (constants mw args))
    (let-match many cs (Some _ xs) ((None _) (fail mw1 here usage)))
    (let-match many xs (Cons _ a rest) ((Nil _) (fail mw1 here usage)))
    (let ((unique mw2) (many floor)) (match many rest (((MacroWorld) w at mw1) ((Result $ Const) _))
      ((Nil _)
        (let ((unique mw2) (many z)) (settled-val-apply mw1 (settled-of many Zero)))
        (values mw2 $ match many z _ ((Some _ h) (Ok _ $ MkConst _ h)) ((None _) (Fail _ "`unary`: `(Zero)` does not check here"))))
      ((Cons _ b more) (values mw1 $ match many more _ ((Nil _) (Ok _ b)) (else (Fail _ usage))))))
    (let-match many floor (Ok _ b) ((Fail _ msg) (fail mw2 here msg)))
    (let-match many a (MkConst _ ha))
    (let-match many b (MkConst _ hb))
    (let ((many za) (many zb)) (values (settled-value _ _ ha) (settled-value _ _ hb)))
    (let-match many (lt-dec zb (Succ za)) (Yes _ _ _ _ le)
      ((No _ _ _ _ _) (fail mw2 here $ str-append "`unary`: " $ str-append (nat-str zb) $ str-append " exceeds " $ nat-str za)))
    (let ((many k) (erased _)) (sub za zb le))
    (let-match many (lt-dec 1024 k) (No _ _ _ _ _)
      ((Yes _ _ _ _ _) (fail mw2 here $ str-append "`unary`: " $ str-append (nat-str k) " successors is beyond the limit")))
    (let ((unique mw3) (many rs)) (succs mw2 k _ hb))
    (let-match many rs (Some _ s) ((None _) (fail mw3 here "`unary`: applying `Succ` does not check here")))
    (let-match many s (MkConst _ hs))
    (let-match many (nat-cmp za (settled-value _ _ hs)) (CEq _ _ _) (else (fail mw3 here "`unary`: the successors do not reach the constant")))
    (let ((unique mw4) (many rt)) (settled-ty-apply mw3 (settled-of erased Eq) (settled-of erased nat-type) (settled-erase _ _ _ ha) (settled-erase _ _ _ hs)))
    (let-match many rt (Some _ th) ((None _) (fail mw4 here "`unary`: the `Eq` the rule needs does not check here")))
    (let ((unique mw5) (many hp)) (mint-settled-erased mw4 _ th (Refl _ za)))
    (values mw5 $ Cons _ (app here (raw here _ _ _ (settled-of many let-match))
      $ Cons _ (raw here _ _ _ (settled-of many erased)) $ Cons _ (raw here _ _ _ hp)
      $ Cons _ (app here (raw here _ _ _ (settled-of many Refl)) $ Cons _ (RawWild here) $ Cons _ (RawWild here) $ Nil _) $ Nil _) $ Nil _))
  (def-fns _ $ (many prove-literal-lt-fn : (unique (MacroWorld) mw at vacant-slot) (many (Pos) here) (many (List $ Raw) args) ->
      (unique (MacroWorld) mw2 at mw) (many (List $ Raw) out))
    (let ((many usage)) "`prove-literal-lt` takes two constants of type `Nat` or `Char`")
    (let ((unique mw1) (many cs)) (constants mw args))
    (let-match many cs (Some _ xs) ((None _) (fail mw1 here usage)))
    (let-match many xs (Cons _ a r1) ((Nil _) (fail mw1 here usage)))
    (let-match many r1 (Cons _ b r2) ((Nil _) (fail mw1 here usage)))
    (let-match many r2 (Nil _) ((Cons _ _ _) (fail mw1 here usage)))
    (let-match many a (MkConst _ ha))
    (let-match many b (MkConst _ hb))
    (let ((many za) (many zb)) (values (settled-value _ _ ha) (settled-value _ _ hb)))
    (let-match many (lt-dec za zb) (Yes _ _ _ _ p)
      ((No _ _ _ _ _) (fail mw1 here $ str-append "`prove-literal-lt`: " $ str-append (nat-str za) $ str-append " is not below " $ nat-str zb)))
    (let ((unique mw2) (many rt)) (settled-ty-apply mw1 (settled-of erased Lt) (settled-erase _ _ _ ha) (settled-erase _ _ _ hb)))
    (let-match many rt (Some _ th) ((None _) (fail mw2 here "`prove-literal-lt`: the `Lt` it mints does not check here")))
    (let ((unique mw3) (many hp)) (mint-settled-erased mw2 _ th p))
    (values mw3 $ Cons _ (raw here _ _ _ hp) $ Nil _))
  (values (MkMacro _ unary-fn) (MkMacro _ prove-literal-lt-fn)))

(def-fns _ $ (many digit-of : (many (Char) c) -> (many (Maybe (Nat)) d))
  (let-match many c (MkChar u))
  (let-match many u (MkU8 code _))
  (let-match many (lt-dec code forty-eight) (No _ _ _ _ le-ge) ((Yes _ _ _ _ _) (None (Nat))))
  (let ((erased ge)) (le-lt-succ _ _ le-ge))
  (let ((many d) (erased _)) (sub code forty-eight ge))
  (match many (lt-dec d ten) _ ((Yes _ _ _ _ _) (Some (Nat) d)) ((No _ _ _ _ _) (None (Nat)))))

(def-fns _ $ (many digits-nat : (subterm many (String) s) (many (Nat) acc) -> (many (Maybe (Nat)) n))
  (let-match many s (SCons c rest) ((SNil) (Some (Nat) acc)))
  (let-match many (digit-of c) (Some _ d) ((None _) (None (Nat))))
  (tail $ digits-nat rest $ nat-add (nat-mul ten acc) d))

(def-fns _ $ (many extern str-nat : (many (String) s) -> (many (Maybe (Nat)) n))
  (let-match many s (SCons c rest) ((SNil) (None (Nat))))
  (let-match many (digit-of c) (Some _ d) ((None _) (None (Nat))))
  (let-match many d (Zero) ((Succ _) (tail $ digits-nat rest d)))
  (match many rest _ ((SNil) (Some (Nat) d)) ((SCons _ _) (None (Nat)))))

(let ((erased sixteen) (erased sixteen-mul)) (mul (Succ (Succ (Zero))) eight))
(let ((erased u16-modulus) (erased u16-modulus-pow2) (erased _)) (pow2 sixteen))
(let ((erased thirty-two) (erased thirty-two-mul)) (mul (Succ (Succ (Succ (Succ (Zero))))) eight))
(let ((erased u32-modulus) (erased u32-modulus-pow2) (erased _)) (pow2 thirty-two))
(let ((erased sixteen-lt) (erased thirty-two-lt))
  (let ((many k) (erased pk)) (mul (Succ (Succ (Zero))) eight))
  (let-match erased (mul-fn _ _ _ _ pk sixteen-mul) (Refl _ _))
  (let ((many t) (erased pt)) (mul (Succ (Succ (Succ (Succ (Zero))))) eight))
  (let-match erased (mul-fn _ _ _ _ pt thirty-two-mul) (Refl _ _))
  (comptime-match many (lt-dec k (sixty-two-many)) (Yes _ _ _ _ l16))
  (comptime-match many (lt-dec t (sixty-two-many)) (Yes _ _ _ _ l32))
  (values l16 l32))
(let ((erased u16-below-u62)) (pow2-lt _ _ _ _ sixteen-lt u16-modulus-pow2 u62-modulus-pow2))
(let ((erased u32-below-u62)) (pow2-lt _ _ _ _ thirty-two-lt u32-modulus-pow2 u62-modulus-pow2))

(def-fns _ $ (erased mul-one-right : (subterm erased (Nat) a) -> (erased (Mul a (Succ (Zero)) a) p))
  (let-match erased a (Succ a1) ((Zero) (MulZero (Succ (Zero)))))
  (MulSucc a1 (Succ (Zero)) a1 a (mul-one-right a1) (add-succ-right a1 (Zero) a1 (add-zero-right a1))))

(def-fns _ $ (erased add-doubles : (erased (Nat) a1 b1 c1 a b c)
    (subterm erased (Add a1 b1 c1) p) (erased (Double a1 a) da) (erased (Double b1 b) db) (erased (Double c1 c) dc) -> (erased (Add a b c) q))
  (let-match erased p (AddSucc a2 _ c2 p2)
    ((AddZero _)
      (let-match erased da (D0))
      (let-match erased (double-fn b1 b c db dc) (Refl _ _))
      (AddZero b)))
  (let-match erased da (DS _ a3 da2))
  (let-match erased dc (DS _ c3 dc2))
  (AddSucc (Succ a3) b (Succ c3) (AddSucc a3 b c3 (add-doubles a2 b1 c2 a3 b c3 p2 da2 db dc2))))

(def-fns _ $ (erased mul-double-right : (erased (Nat) a b1 c1 b c)
    (subterm erased (Mul a b1 c1) p) (erased (Double b1 b) db) (erased (Double c1 c) dc) -> (erased (Mul a b c) q))
  (let-match erased p (MulSucc a1 _ e1 _ p1 ad)
    ((MulZero _) (let-match erased dc (D0)) (MulZero b)))
  (let ((erased e) (erased de)) (double e1))
  (MulSucc a1 b e c (mul-double-right a1 b1 e1 b e p1 db de) (add-doubles e1 b1 c1 e b c ad de db dc)))

(def-fns _ $ (erased pow2-mul : (erased (Nat) m n k a b c)
    (erased (Pow2 m a) pa) (subterm erased (Pow2 n b) pb) (erased (Add m n k) s) (erased (Pow2 k c) pc) -> (erased (Mul a b c) r))
  (let-match erased pb (PS n1 b1 _ pb1 db)
    ((P0)
      (let-match erased (add-fn m (Zero) k m s (add-zero-right m)) (Refl _ _))
      (let-match erased (pow2-fn m a c pa pc) (Refl _ _))
      (mul-one-right a)))
  (let ((erased k1) (erased e) (erased s1)) (add-succ-right-inv m n1 k s))
  (let-match erased e (Refl _ _))
  (let-match erased pc (PS _ c1 _ pc1 dc))
  (mul-double-right a b1 c1 b c (pow2-mul m n1 k1 a b1 c1 pa pb1 s1 pc1) db dc))

(def-fns _ $ (erased mul-le-mono : (erased (Nat) c q m x y) (erased (Lt c (Succ q)) l) (subterm erased (Mul c m x) p) (erased (Mul q m y) r) -> (erased (Lt x (Succ y)) o))
  (let-match erased p (MulSucc c1 _ x1 _ p1 ax) ((MulZero _) (LtZ y)))
  (let-match erased l (LtS _ _ l1))
  (let-match erased r (MulSucc q1 _ y1 _ r1 ay) (absurd (MulZero _) l1))
  (add-lt-mono m x1 (Succ y1) x (Succ y) (add-comm _ _ _ ax) (add-succ-right _ _ _ (add-comm _ _ _ ay)) (mul-le-mono c1 q1 m x1 y1 l1 p1 r1)))

(def-fns _ $ (erased div-small : (erased (Nat) q c k m r n s) (erased (Mul q c m) mm) (erased (Add m r n) ad) (erased (Lt n s) ns) (erased (Mul k c s) ks) -> (erased (Lt q k) l))
  (let-match erased (lt-dec q k) (Yes _ _ _ _ l)
    (absurd (No _ _ _ _ ge) (lt-asym n m (lt-le-trans n s m ns (mul-le-mono k q c s m (le-lt-succ _ _ ge) ks mm)) (add-le-left m r n ad))))
  l)

(def-fns _ $ (erased digit-lt : (erased (Nat) b n c lo hi t v)
    (erased (Lt lo b) pl) (subterm erased (Lt hi n) ph) (erased (Mul hi b t) mt) (erased (Add t lo v) av) (erased (Mul n b c) mc) -> (erased (Lt v c) r))
  (match erased ph _
    ((LtZ _)
      (let-match erased mc (MulSucc _ _ c1 _ _ ac))
      (let-match erased mt (MulZero _))
      (let-match erased av (AddZero _))
      (lt-le-trans lo b c pl (add-le-left b c1 c (add-comm c1 b c ac))))
    ((LtS h1 n1 ph1)
      (let-match erased mc (MulSucc _ _ c1 _ mc1 ac))
      (let-match erased mt (MulSucc _ _ t1 _ mt1 tb))
      (let ((erased v1) (erased av1)) (add t1 lo))
      (let ((erased bl) (erased abl) (erased tbl)) (add-reassoc t1 b lo t v tb av))
      (let ((erased x) (erased ax)) (add v1 b))
      (let ((erased lb) (erased alb) (erased tlb)) (add-reassoc t1 lo b v1 x av1 ax))
      (let-match erased (add-fn lo b lb bl alb (add-comm b lo bl abl)) (Refl _ _))
      (let-match erased (add-fn t1 bl x v tlb tbl) (Refl _ _))
      (add-lt-mono b v1 c1 v c (add-comm v1 b v ax) (add-comm c1 b c ac) (digit-lt b n1 c1 lo h1 t1 v1 pl ph1 mt1 av1 mc1)))))

(def-fns _ $ (erased str-bytes-fn : (erased (String) s) (erased (List (U8)) xs ys)
    (subterm erased (StrBytes s xs) p) (erased (StrBytes s ys) q) -> (erased (Eq (List (U8)) xs ys) e))
  (match erased p _
    ((SBNil) (let-match erased q (SBNil)) (Refl (List (U8)) xs))
    ((SBCons _ s1 xs1 p1)
      (let-match erased q (SBCons _ _ ys1 q1))
      (match erased (str-bytes-fn s1 xs1 ys1 p1 q1) _ ((Refl _ _) (Refl (List (U8)) xs))))))

(def-fns _ $ (erased splice-whole : (erased Type A) (erased (List A) xs) (erased (Nat) n) (subterm erased (Length A xs n) l) ->
    (erased (Splice A xs (Zero) n xs xs) p))
  (match erased l _
    ((LengthNil _) (SpliceNil A (Nil A)))
    ((LengthCons _ x rest n1 l1) (SpliceHere A x x rest n1 rest rest (splice-whole A rest n1 l1)))))

(def-fns _ $ (erased splice-whole-eq : (erased Type A) (erased (List A) xs ys zs) (erased (Nat) n)
    (subterm erased (Splice A xs (Zero) n ys zs) p) (erased (Length A xs n) l) -> (erased (Eq (List A) zs ys) e))
  (match erased p _
    ((SpliceNil _ _) (let-match erased l (LengthNil _)) (Refl (List A) zs))
    ((SpliceHere _ _ _ xs1 n1 ys1 zs1 p1)
      (let-match erased l (LengthCons _ _ _ _ l1))
      (match erased (splice-whole-eq A xs1 ys1 zs1 n1 p1 l1) _ ((Refl _ _) (Refl (List A) zs))))))

(def-fns _ $ (erased repeat-length : (erased Type A) (erased (Nat) n) (erased A x) (erased (List A) xs)
    (subterm erased (Repeat A n x xs) p) -> (erased (Length A xs n) q))
  (let-match erased p (RepeatCons _ k _ rest p1) ((RepeatNil _ _) (LengthNil _)))
  (LengthCons _ x rest k (repeat-length _ k x rest p1)))

(def-adts $ (LE : ((List (U8)) ds) ((Nat) v) -> Type)
  enum
  (many LEEnd : -> (LE (Nil (U8)) (Zero)))
  (many LEByte : (erased (Nat) d w m v) (erased (Lt d u8-modulus) pd) (erased (List (U8)) ds)
     (erased (LE ds w) p) (erased (Mul w u8-modulus m) mm) (erased (Add m d v) a) -> (LE (Cons (U8) (MkU8 d pd) ds) v)))

(def-fns _ $ (erased le-bound : (erased (List (U8)) ds) (erased (Nat) v n e c) (subterm erased (LE ds v) p)
    (erased (Length (U8) ds n) l) (erased (Mul n eight e) me) (erased (Pow2 e c) pc) -> (erased (Lt v c) r))
  (let-match erased p (LEByte d w m _ pd ds1 p1 mm a)
    ((LEEnd)
      (let-match erased l (LengthNil _))
      (let-match erased me (MulZero _))
      (let-match erased pc (P0))
      (LtZ (Zero))))
  (let-match erased l (LengthCons _ _ _ n1 l1))
  (let-match erased me (MulSucc _ _ e1 _ me1 ae))
  (let ((erased c1) (erased pc1) (erased _)) (pow2 e1))
  (digit-lt u8-modulus c1 c d w m v pd (le-bound ds1 w n1 e1 c1 p1 l1 me1 pc1) mm a (pow2-mul _ _ _ _ _ _ pc1 u8-modulus-pow2 ae pc)))

(def-fns _ $ (erased le-fn : (erased (List (U8)) ds) (erased (Nat) v1 v2) (subterm erased (LE ds v1) p) (erased (LE ds v2) q) ->
    (erased (Eq (Nat) v1 v2) e))
  (let-match erased p (LEByte _ w1 _ _ _ ds1 p1 mm1 a1) ((LEEnd) (let-match erased q (LEEnd) (absurd LEByte)) (Refl (Nat) v1)))
  (let-match erased q (LEByte _ w2 _ _ _ _ q1 mm2 a2) (absurd LEEnd))
  (let-match erased (le-fn ds1 w1 w2 p1 q1) (Refl _ _))
  (let-match erased (mul-fn _ _ _ _ mm1 mm2) (Refl _ _))
  (let-match erased (add-fn _ _ _ _ a1 a2) (Refl _ _))
  (Refl (Nat) v1))

(def-fns _ $ (many le-decode-from : (subterm many (List (U8)) st) (erased (List (U8)) ys ds) (erased (LRevOnto (U8) st ys ds) h)
    (many (Nat) acc) (erased (LE ys acc) p) -> (many (Nat) v) (erased (LE ds v) q))
  (let-match many st (Cons _ hd st1) ((Nil _) (let-match erased h (LRevNil _ _) (absurd LRevCons)) (values acc p)))
  (let-match erased h (LRevCons _ _ _ _ _ h1) (absurd LRevNil))
  (let-match many hd (MkU8 d pd))
  (let ((many m) (erased mm)) (mul acc u8-modulus))
  (let ((many v) (erased a)) (add m d))
  (tail $ le-decode-from st1 (Cons (U8) (MkU8 d pd) ys) ds h1 v (LEByte d acc m v pd ys p mm a)))

(def-fns _ $ (many le-decode : (erased (List (U8)) ds) (subterm many (Bytes ds) b) (erased (Nat) v) (erased (LE ds v) p) -> (many v is out))
  (let ((many st) (erased h)) (bytes-unload _ b (Nil _) ds (LRevNil _ ds)))
  (let ((many out) (erased q)) (le-decode-from st (Nil _) ds h (Zero) (LEEnd)))
  (let-match erased (le-fn ds v out p q) (Refl _ _))
  out)

;! suppress warn BCons
(def-adts $ (LEDigits : ((List (U8)) st) ((Nat) w) ((Nat) v) -> Type)
  enum
  (many LEDNil : (erased (Nat) v) -> (LEDigits (Nil (U8)) v v))
  (many LEDCons : (erased (Nat) d w m w2 v) (erased (Lt d u8-modulus) pd) (erased (List (U8)) st)
     (erased (Mul w u8-modulus m) mm) (erased (Add m d w2) a) (erased (LEDigits st w2 v) p) -> (LEDigits (Cons (U8) (MkU8 d pd) st) w v)))

(def-fns _ $ (many le-encode-reload : (subterm many (List (U8)) st) (erased (Nat) w v) (erased (LEDigits st w v) g)
    (erased (List (U8)) ys) (unique (Bytes ys) acc) (erased (LE ys w) p)
    (erased (Nat) j k n) (erased (Length (U8) st j) ls) (erased (Length (U8) ys k) l) (erased (Add j k n) s) ->
    (erased (List (U8)) ds) (unique (Bytes ds) b) (erased (LE ds v) q) (erased (Length (U8) ds n) ln))
  (let-match many st (Cons _ hd st1)
    ((Nil _)
      (let-match erased g (LEDNil _) (absurd LEDCons))
      (let-match erased ls (LengthNil _))
      (let-match erased s (AddZero _))
      (values ys acc p l)))
  (let-match erased g (LEDCons d _ m w2 _ pd _ mm a g1) (absurd LEDNil))
  (let-match erased ls (LengthCons _ _ _ j1 ls1))
  (tail $ le-encode-reload st1 w2 v g1 (Cons (U8) hd ys) (BCons _ hd acc) (LEByte d w m w2 pd ys p mm a)
    j1 (Succ k) n ls1 (LengthCons _ _ _ _ l) (add-unshift j1 k n s)))

(def-fns _ $ (many le-encode-from : (subterm many (Nat) n) (many (Nat) w) (erased (Nat) e c) (erased (Mul n eight e) me) (erased (Pow2 e c) pc)
    (erased (Lt w c) pw) (many (List (U8)) st) (erased (Nat) v) (erased (LEDigits st w v) g)
    (erased (Nat) j t) (erased (Length (U8) st j) ls) (erased (Add n j t) s) ->
    (erased (List (U8)) ds) (unique (Bytes ds) b) (erased (LE ds v) p) (erased (Length (U8) ds t) l))
  (let-match many n (Succ n1)
    ((Zero)
      (let-match erased me (MulZero _))
      (let-match erased pc (P0))
      (let-match erased pw (LtZ _) (absurd (LtS _ _ q) q))
      (let-match erased s (AddZero _))
      (tail $ le-encode-reload st (Zero) v g (Nil (U8)) (BNil) (LEEnd) j (Zero) j ls (LengthNil _) (add-zero-right j))))
  (let-match erased me (MulSucc _ _ e1 _ me1 ae))
  (let ((erased c1) (erased pc1) (erased _)) (pow2 e1))
  (let ((many w1) (many d) (erased m) (erased mm) (erased a) (erased pd)) (divmod w u8-modulus u8-modulus-pos))
  (tail $ le-encode-from n1 w1 e1 c1 me1 pc1 (div-small w1 u8-modulus c1 m d w c mm a pw (pow2-mul _ _ _ _ _ _ pc1 u8-modulus-pow2 ae pc))
    (Cons (U8) (MkU8 d pd) st) v (LEDCons d w1 m w v pd st mm a g) (Succ j) t (LengthCons _ _ _ _ ls) (add-unshift n1 j t s)))

(def-fns _ $ (many le-encode : (subterm many (Nat) n) (many (Nat) v) (erased (Nat) e c) (erased (Mul n eight e) me) (erased (Pow2 e c) pc)
    (erased (Lt v c) pv) -> (erased (List (U8)) ds) (unique (Bytes ds) b) (erased (LE ds v) p) (erased (Length (U8) ds n) l))
  (tail $ le-encode-from n v e c me pc pv (Nil _) v (LEDNil v) (Zero) n (LengthNil _) (add-zero-right n)))
;! restore warn BCons

(def-fns _ $ (many bytes-sub-unique : (erased (List (U8)) xs ds) (unique (Bytes xs) b) (many (Nat) i n)
    (erased (Splice (U8) xs i n ds xs) range) -> (unique (Bytes ds) c) (unique b is r at b))
  (let ((erased _) (unique z) (erased pz)) (bytes-make n (MkU8 (Zero) u8-modulus-pos)))
  (let ((erased lz)) (repeat-length _ _ _ _ pz))
  (let ((erased _) (unique z2) (unique b2) (erased sp)) (bytes-blit _ _ _ _ b i z (Zero) n range (splice-whole _ _ _ lz)))
  (let-match erased (splice-whole-eq _ _ _ _ _ sp lz) (Refl _ _))
  (values z2 b2))

(def-fns _ $ (many le-get : (erased (List (U8)) xs ds) (unique (Bytes xs) b) (many (Nat) i n)
    (erased (Splice (U8) xs i n ds xs) range) (erased (Nat) v) (erased (LE ds v) p) -> (many v is w) (unique b is r at b))
  (let ((unique z) (unique b2)) (bytes-sub-unique _ _ b i n range))
  (values (le-decode _ (share z) v p) b2))

(def-fns _ $ (many le-set : (erased (List (U8)) xs old) (unique (Bytes xs) b) (many (Nat) i n v) (erased (Nat) e c)
    (erased (Mul n eight e) me) (erased (Pow2 e c) pc) (erased (Lt v c) pv) (erased (Splice (U8) xs i n old xs) range) ->
    (erased (List (U8)) ds ys) (unique (Bytes ys) r at b) (erased (Splice (U8) xs i n ds ys) sp) (erased (LE ds v) q))
  (let ((erased ds) (unique d) (erased q) (erased l)) (le-encode n v e c me pc pv))
  (let ((erased ys) (unique r) (unique _) (erased sp)) (bytes-blit _ _ _ _ d (Zero) b i n (splice-whole _ _ _ l) range))
  (values ds ys r sp q))

(def-fns _ $ (many extern bytes-get16 : (erased (List (U8)) xs ds) (unique (Bytes xs) b) (many (Nat) i)
    (erased (Splice (U8) xs i (Succ (Succ (Zero))) ds xs) range) (erased (Nat) v) (erased (LE ds v) p) -> (many v is w) (unique b is r at b))
  (le-get _ _ b i (Succ (Succ (Zero))) range v p))

(def-fns _ $ (many extern bytes-get16-many : (erased (List (U8)) xs ds) (many (Bytes xs) b) (many (Nat) i)
    (erased (Splice (U8) xs i (Succ (Succ (Zero))) ds xs) range) (erased (Nat) v) (erased (LE ds v) p) -> (many v is w))
  (le-decode _ (share (bytes-sub _ b i (Succ (Succ (Zero))) _ range)) v p))

(def-fns _ $ (many extern bytes-set16 : (erased (List (U8)) xs old) (unique (Bytes xs) b) (many (Nat) i v)
    (erased (Splice (U8) xs i (Succ (Succ (Zero))) old xs) range) (erased (Lt v u16-modulus) pv) ->
    (erased (List (U8)) ds ys) (unique (Bytes ys) r at b) (erased (Splice (U8) xs i (Succ (Succ (Zero))) ds ys) sp) (erased (LE ds v) q))
  (le-set _ _ b i (Succ (Succ (Zero))) v sixteen u16-modulus sixteen-mul u16-modulus-pow2 pv range))

(def-fns _ $ (many extern str-get16 : (many (String) s) (many (Nat) i) (erased (List (U8)) xs ds) (erased (StrBytes s xs) sb)
    (erased (Splice (U8) xs i (Succ (Succ (Zero))) ds xs) range) (erased (Nat) v) (erased (LE ds v) p) -> (many v is w))
  (let ((erased ys) (unique b) (erased sb1)) (str-bytes-copy s))
  (let-match erased (str-bytes-fn s ys xs sb1 sb) (Refl _ _))
  (bytes-get16-many _ _ (share b) i range v p))

(def-fns _ $ (many extern bytes-get32 : (erased (List (U8)) xs ds) (unique (Bytes xs) b) (many (Nat) i)
    (erased (Splice (U8) xs i (Succ (Succ (Succ (Succ (Zero))))) ds xs) range) (erased (Nat) v) (erased (LE ds v) p) -> (many v is w) (unique b is r at b))
  (le-get _ _ b i (Succ (Succ (Succ (Succ (Zero))))) range v p))

(def-fns _ $ (many extern bytes-get32-many : (erased (List (U8)) xs ds) (many (Bytes xs) b) (many (Nat) i)
    (erased (Splice (U8) xs i (Succ (Succ (Succ (Succ (Zero))))) ds xs) range) (erased (Nat) v) (erased (LE ds v) p) -> (many v is w))
  (le-decode _ (share (bytes-sub _ b i (Succ (Succ (Succ (Succ (Zero))))) _ range)) v p))

(def-fns _ $ (many extern bytes-set32 : (erased (List (U8)) xs old) (unique (Bytes xs) b) (many (Nat) i v)
    (erased (Splice (U8) xs i (Succ (Succ (Succ (Succ (Zero))))) old xs) range) (erased (Lt v u32-modulus) pv) ->
    (erased (List (U8)) ds ys) (unique (Bytes ys) r at b) (erased (Splice (U8) xs i (Succ (Succ (Succ (Succ (Zero))))) ds ys) sp) (erased (LE ds v) q))
  (le-set _ _ b i (Succ (Succ (Succ (Succ (Zero))))) v thirty-two u32-modulus thirty-two-mul u32-modulus-pow2 pv range))

(def-fns _ $ (many extern str-get32 : (many (String) s) (many (Nat) i) (erased (List (U8)) xs ds) (erased (StrBytes s xs) sb)
    (erased (Splice (U8) xs i (Succ (Succ (Succ (Succ (Zero))))) ds xs) range) (erased (Nat) v) (erased (LE ds v) p) -> (many v is w))
  (let ((erased ys) (unique b) (erased sb1)) (str-bytes-copy s))
  (let-match erased (str-bytes-fn s ys xs sb1 sb) (Refl _ _))
  (bytes-get32-many _ _ (share b) i range v p))

(def-fns _ $ (many cmp-flip : (erased Type T) (erased (TyCtor (T x) (T y) -> Type) R) (erased T a b)
    (many (Cmp T R a b) c) -> (many (Cmp T R b a) d))
  (match many c _
    ((CLt _ _ _ _ p) (CGt T R b a p))
    ((CEq _ _ _) (CEq T R a))
    ((CGt _ _ _ _ q) (CLt T R b a q))))

(def-adts
  ((BytesLt : ((List (U8)) a) ((List (U8)) b) -> Type)
    enum
    (many BLtNil : (erased (U8) d) (erased (List (U8)) t) -> (BytesLt (Nil (U8)) (Cons (U8) d t)))
    (many BLtHead : (erased (Nat) c d) (erased (Lt c u8-modulus) pc) (erased (Lt d u8-modulus) pd)
       (erased (List (U8)) s t) (erased (Lt c d) p)
       -> (BytesLt (Cons (U8) (MkU8 c pc) s) (Cons (U8) (MkU8 d pd) t)))
    (many BLtTail : (erased (U8) c) (erased (List (U8)) s t) (erased (BytesLt s t) p)
       -> (BytesLt (Cons (U8) c s) (Cons (U8) c t)))))

;! suppress warn Bytes
(def-fns _ $ (erased bytes-lt-lift : (erased (List (U8)) st s t a b) (subterm erased (LRevOnto (U8) st s a) pa) (erased (LRevOnto (U8) st t b) pb)
    (erased (BytesLt s t) p) -> (erased (BytesLt a b) q))
  (let-match erased pa (LRevCons _ c st1 _ _ pa1) ((LRevNil _ _) (let-match erased pb (LRevNil _ _) (absurd LRevCons)) p))
  (let-match erased pb (LRevCons _ _ _ _ _ pb1) (absurd LRevNil))
  (bytes-lt-lift st1 (Cons (U8) c s) (Cons (U8) c t) a b pa1 pb1 (BLtTail c s t p)))

(def-fns _ $ (many bytes-lex-from : (erased (List (U8)) s t) (subterm many (Bytes s) a) (many (Bytes t) b)
    (erased (List (U8)) st xs ys) (erased (LRevOnto (U8) st s xs) pa) (erased (LRevOnto (U8) st t ys) pb) ->
    (many (Cmp (List (U8)) BytesLt xs ys) r))
  (let-match many a (BCons s1 hc ta)
    ((BNil)
      (let-match many b (BCons t1 hd _) ((BNil) (let-match erased (rev-fn _ st (Nil _) xs ys pa pb) (Refl _ _)) (CEq _ _ xs)))
      (CLt _ _ xs ys $ bytes-lt-lift st s t xs ys pa pb $ BLtNil hd t1)))
  (let-match many b (BCons t1 hd tb) ((BNil) (CGt _ _ xs ys $ bytes-lt-lift st t s ys xs pb pa $ BLtNil hc s1)))
  (let-match many hc (MkU8 c pc))
  (let-match many hd (MkU8 d pd))
  (let-match many (nat-cmp c d) (CEq _ _ _)
    ((CLt _ _ _ _ p) (CLt _ _ xs ys $ bytes-lt-lift st s t xs ys pa pb $ BLtHead c d pc pd s1 t1 p))
    ((CGt _ _ _ _ p) (CGt _ _ xs ys $ bytes-lt-lift st t s ys xs pb pa $ BLtHead d c pd pc t1 s1 p)))
  (let-match erased (lt-unique c u8-modulus pc pd) (Refl _ _))
  (tail $ bytes-lex-from s1 t1 ta tb (Cons (U8) hc st) xs ys (LRevCons _ _ st s1 xs pa) (LRevCons _ _ st t1 ys pb)))

(def-fns _ $ (many bytes-lex : (erased (List (U8)) xs ys) (subterm many (Bytes xs) a) (many (Bytes ys) b) ->
    (many (Cmp (List (U8)) BytesLt xs ys) c))
  (tail $ bytes-lex-from xs ys a b (Nil _) xs ys (LRevNil _ xs) (LRevNil _ ys)))
;! restore warn Bytes

(def-fns _ $ (many extern bytes-fill : (erased (List (U8)) xs old) (unique (Bytes xs) b) (many (Nat) i n) (many (U8) x)
    (erased (Splice (U8) xs i n old xs) range) ->
    (erased (List (U8)) rs ys) (unique (Bytes ys) r at b)
    (erased (Repeat (U8) n x rs) rep) (erased (Splice (U8) xs i n rs ys) p))
  (let ((erased rs) (unique d) (erased rep)) (bytes-make n x))
  (let ((erased ys) (unique r) (unique _) (erased p)) (bytes-blit _ _ _ _ d (Zero) b i n (splice-whole _ _ _ (repeat-length _ _ _ _ rep)) range))
  (values rs ys r rep p))

(def-fns _ $ (many extern bytes-cmp-many : (erased (List (U8)) xs ys as bs)
    (many (Bytes xs) a) (many (Nat) i m) (many (Bytes ys) b) (many (Nat) j n)
    (erased (Splice (U8) xs i m as xs) ra) (erased (Splice (U8) ys j n bs ys) rb) ->
    (many (Cmp (List (U8)) BytesLt as bs) c))
  (bytes-lex _ _ (share (bytes-sub _ a i m _ ra)) (share (bytes-sub _ b j n _ rb))))

(def-fns _ $ (many extern bytes-cmp-unique-many : (erased (List (U8)) xs ys as bs)
    (unique (Bytes xs) a) (many (Nat) i m) (many (Bytes ys) b) (many (Nat) j n)
    (erased (Splice (U8) xs i m as xs) ra) (erased (Splice (U8) ys j n bs ys) rb) ->
    (many (Cmp (List (U8)) BytesLt as bs) c) (unique a is a2 at a))
  (let ((unique sa) (unique a2)) (bytes-sub-unique _ _ a i m ra))
  (values (bytes-lex _ _ (share sa) (share (bytes-sub _ b j n _ rb))) a2))

(def-fns _ $ (many extern bytes-cmp : (erased (List (U8)) xs ys as bs)
    (unique (Bytes xs) a) (many (Nat) i m) (unique (Bytes ys) b) (many (Nat) j n)
    (erased (Splice (U8) xs i m as xs) ra) (erased (Splice (U8) ys j n bs ys) rb) ->
    (many (Cmp (List (U8)) BytesLt as bs) c) (unique a is a2 at a) (unique b is b2 at b))
  (let ((unique sa) (unique a2)) (bytes-sub-unique _ _ a i m ra))
  (let ((unique sb) (unique b2)) (bytes-sub-unique _ _ b j n rb))
  (values (bytes-lex _ _ (share sa) (share sb)) a2 b2))
