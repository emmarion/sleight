(def-adts
  ((Lr : ((List (Copy (Bool))) bs) ((List (Copy (Nat))) ks) ((Nat) n) ((List (Rn)) L) -> Type)
    enum
    (many LrN : (erased (List (Copy (Bool))) bs) (erased (List (Copy (Nat))) ks) -> (Lr bs ks (Zero) (Nil (Rn))))
    (many LrC : (erased (List (Copy (Bool))) bs) (erased (List (Copy (Nat))) ks) (erased (Nat) n) (erased (Bool) b) (erased (Nat) k) (erased (List (Rn)) L)
       (erased (Lr bs ks n L) lr) (erased (Nth (Copy (Bool)) bs n (MkCopy (Bool) b)) nb) (erased (Nth (Copy (Nat)) ks n (MkCopy (Nat) k)) nk)
       -> (Lr bs ks (Succ n) (Cons (Rn) (MkRn b k) L)))))

(def-adts
  ((Sfx : ((List (Rn)) L R) -> Type)
    enum
    (many SfR : (erased (List (Rn)) L) -> (Sfx L L))
    (many SfC : (erased (List (Rn)) L R) (erased (Rn) x) (erased (Sfx L (Cons (Rn) x R)) s) -> (Sfx L R))))

(def-adts $ (St : ((List (Rn)) L) -> Type)
  enum
  (many MkSt : (erased (List (Rn)) L) (erased (List (Copy (Bool))) bs) (erased (List (Copy (Nat))) ks) (many (Nat) n) (erased (Lr bs ks n L) lr)
     (many (Nat) cap) (erased (Length (Copy (Bool)) bs cap) lb) (erased (Length (Copy (Nat)) ks cap) lk)
     (unique (Array (Copy (Bool)) bs) ab) (unique (Array (Copy (Nat)) ks) ak) -> (St L)))

(def-adts
  ((StRd : ((List (Rn)) R) -> Type)
    enum
    (many SrNil : -> (StRd (Nil (Rn))))
    (many SrCons : (many (Bool) b) (many (Nat) k) (erased (List (Rn)) R) -> (StRd (Cons (Rn) (MkRn b k) R)))))

(def-fns _ $ (erased lr-len : (erased (List (Copy (Bool))) bs) (erased (List (Copy (Nat))) ks) (erased (Nat) n) (erased (List (Rn)) L)
    (subterm erased (Lr bs ks n L) lr) -> (erased (Length (Rn) L n) p))
  (let-match erased lr (LrC _ _ n1 b k L1 lr1 _ _) ((LrN _ _) (LengthNil _)))
  (LengthCons _ (MkRn b k) L1 n1 (lr-len bs ks n1 L1 lr1)))

(def-fns _ $ (erased lr-sfx : (erased (List (Copy (Bool))) bs) (erased (List (Copy (Nat))) ks) (erased (Nat) n p) (erased (List (Rn)) L R)
    (erased (Lr bs ks n L) lr) (subterm erased (Sfx L R) s) (erased (Length (Rn) R p) l) -> (erased (Lr bs ks p R) r))
  (match erased s _
    ((SfR _)
      (let-match erased (length-fn _ L n p (lr-len bs ks n L lr) l) (Refl _ _))
      lr)
    ((SfC _ _ x s1)
      (let ((erased r1)) (lr-sfx bs ks n (Succ p) L (Cons (Rn) x R) lr s1 (LengthCons _ x R p l)))
      (let-match erased r1 (LrC _ _ _ _ _ _ lr1 _ _))
      lr1)))

(def-fns _ $ (erased lr-agr : (erased (List (Copy (Bool))) bs bs2) (erased (List (Copy (Nat))) ks ks2) (erased (Nat) n q) (erased (List (Rn)) L)
    (subterm erased (Lr bs ks n L) lr) (erased (Agr (Copy (Bool)) bs bs2 q) gb) (erased (Agr (Copy (Nat)) ks ks2 q) gk) (erased (Lt n (Succ q)) le)
    -> (erased (Lr bs2 ks2 n L) r))
  (let-match erased lr (LrC _ _ n1 b k L1 lr1 nb nk) ((LrN _ _) (LrN bs2 ks2)))
  (let-match erased le (LtS _ _ lt))
  (LrC bs2 ks2 n1 b k L1 (lr-agr bs bs2 ks ks2 n1 q L1 lr1 gb gk (lt-weaken n1 q lt))
    (agr-nth _ bs bs2 q n1 _ gb nb lt) (agr-nth _ ks ks2 q n1 _ gk nk lt)))

(def-fns _ $ (many st-new : (many (Nat) cap) -> (unique (St (Nil (Rn))) s))
  (let ((erased bs) (unique ab) (erased rb)) (array-make (Bool) cap (BFalse)))
  (let ((erased ks) (unique ak) (erased rk)) (array-make (Nat) cap 0))
  (MkSt (Nil (Rn)) bs ks (Zero) (LrN bs ks) cap (repeat-length _ _ _ _ rb) (repeat-length _ _ _ _ rk) ab ak))

(def-fns _ $ (many st-len : (erased (List (Rn)) L) (unique (St L) s) -> (many (Nat) n) (erased (Length (Rn) L n) p) (unique s is s2 at s))
  (let-match unique s (MkSt _ bs ks n lr cap lb lk ab ak u))
  (values n (lr-len bs ks n L lr) (at unique (u L bs ks n lr cap lb lk ab ak))))

(def-fns _ $ (many st-rd : (erased (List (Rn)) L R) (unique (St L) s) (many (Nat) p) (erased (Sfx L R) sf) (erased (Length (Rn) R p) l)
    -> (many (StRd R) r) (unique s is s2 at s))
  (let-match unique s (MkSt _ bs ks n lr cap lb lk ab ak u))
  (let ((erased lp)) (lr-sfx bs ks n p L R lr sf l))
  (let-match many p (Succ p1) ((Zero) (let-match erased lp (LrN _ _)) (values (SrNil) (at unique (u L bs ks n lr cap lb lk ab ak)))))
  (let-match erased lp (LrC _ _ _ b k R1 _ nb nk))
  (let ((many bv) (unique ab2)) (array-get _ _ ab p1 b nb))
  (let ((many kv) (unique ak2)) (array-get _ _ ak p1 k nk))
  (values (SrCons bv kv R1) (at unique (u L bs ks n lr cap lb lk (at) ab2 (at) ak2))))

(def-fns _ $ (many st-cut : (erased (List (Rn)) L R) (unique (St L) s) (many (Nat) p) (erased (Sfx L R) sf) (erased (Length (Rn) R p) l)
    -> (unique (St R) s2 at s))
  (let-match unique s (MkSt _ bs ks n lr cap lb lk ab ak u))
  (u R bs ks p (lr-sfx bs ks n p L R lr sf l) cap lb lk (at) ab (at) ak))

(let ((erased lt0-u62)) (prove-literal-lt 0 m62))
(let ((erased lt1-u62)) (prove-literal-lt 1 m62))

(def-fns _ $ (erased imm-cbool : (erased (Bool) b) -> (erased (Imm (Copy (Bool)) (MkCopy (Bool) b)) r))
  (let ((erased ib)) (match erased b (((Imm (Bool) b) i))
    ((BFalse) (ImmCoerce _ _ _ _ _ _ (coercible-sym (coercible-tag (Shared) BFalse)) (ImmNat 1 lt1-u62)))
    ((BTrue) (ImmCoerce _ _ _ _ _ _ (coercible-sym (coercible-tag (Shared) BTrue)) (ImmNat 0 lt0-u62)))))
  (ImmCoerce _ _ _ _ _ _ (coercible-wrap (Shared) MkCopy (Bool) b) ib))

(def-fns _ $ (erased imm-cnat : (erased (Nat) k) (erased (Lt k u62-modulus) p) -> (erased (Imm (Copy (Nat)) (MkCopy (Nat) k)) r))
  (ImmCoerce _ _ _ _ _ _ (coercible-wrap (Shared) MkCopy (Nat) k) (ImmNat k p)))

(def-fns _ $ (erased lr-le : (erased (List (Copy (Bool))) bs) (erased (List (Copy (Nat))) ks) (erased (Nat) n cap) (erased (List (Rn)) L)
    (erased (Lr bs ks n L) lr) (erased (Length (Copy (Bool)) bs cap) l) -> (erased (Lt n (Succ cap)) le))
  (let-match erased lr (LrC _ _ n1 _ _ _ _ nb _) ((LrN _ _) (LtZ cap)))
  (LtS n1 cap (nth-lt-length _ bs n1 cap _ nb l)))

(def-adts
  ((Fit2 : ((Nat) a b) -> Type)
    enum
    (many MkFit2 : (erased (Nat) a b) (erased (Lt a u62-modulus) pa) (erased (Lt b u62-modulus) pb) -> (Fit2 a b))))

(def-fns _ $ (many fit2 : (many (Nat) a b) -> (many (ErasedMaybe (Fit2 a b)) r))
  (let-match many (nat-fits-u62 a) (Yes _ _ _ _ pa) ((No _ _ _ _ _) (ENone _)))
  (let-match many (nat-fits-u62 b) (Yes _ _ _ _ pb) ((No _ _ _ _ _) (ENone _)))
  (ESome _ (MkFit2 a b pa pb)))

(def-fns _ $ (many place-k : (erased (List (Copy (Nat))) ks) (unique (Array (Copy (Nat)) ks) ak) (many (Nat) i) (many (Nat) k)
    (erased (Nat) cap) (erased (Length (Copy (Nat)) ks cap) l) (erased (Lt i cap) lt)
    -> (erased (List (Copy (Nat))) ks2) (unique (Array (Copy (Nat)) ks2) ak2 at ak) (erased (SetNth (Copy (Nat)) ks i (MkCopy (Nat) k) ks2) st))
  (let ((erased w) (erased nt)) (nth-exists _ ks cap i l lt))
  (let-match erased w (MkCopy _ wv))
  (let ((many ov) (unique ak1)) (array-get _ _ ak i wv nt))
  (let-match many (fit2 ov k) (ESome _ ff) ((ENone _) (array-place _ _ ak1 i (MkCopy _ k) w nt)))
  (let-match erased ff (MkFit2 _ _ po pk))
  (array-place-imm _ _ ak1 i (MkCopy _ k) w nt (imm-cnat wv po) (imm-cnat k pk)))

(def-fns _ $ (many st-place : (erased (List (Rn)) L) (erased (List (Copy (Bool))) bs) (erased (List (Copy (Nat))) ks) (many (Nat) n) (erased (Lr bs ks n L) lr)
    (erased (Nat) cap) (erased (Length (Copy (Bool)) bs cap) lb) (erased (Length (Copy (Nat)) ks cap) lk) (erased (Lt n cap) lt)
    (unique (Array (Copy (Bool)) bs) ab) (unique (Array (Copy (Nat)) ks) ak) (many (Bool) b) (many (Nat) k)
    -> (erased (List (Copy (Bool))) bs2) (erased (List (Copy (Nat))) ks2) (erased (Lr bs2 ks2 (Succ n) (Cons (Rn) (MkRn b k) L)) lr2)
       (erased (Length (Copy (Bool)) bs2 cap) lb2) (erased (Length (Copy (Nat)) ks2 cap) lk2)
       (unique (Array (Copy (Bool)) bs2) ab2 at ab) (unique (Array (Copy (Nat)) ks2) ak2 at ak))
  (let ((erased w) (erased nt)) (nth-exists _ bs cap n lb lt))
  (let-match erased w (MkCopy _ wv))
  (let ((erased bs2) (unique ab2) (erased sb)) (array-place-imm _ _ ab n (MkCopy _ b) w nt (imm-cbool wv) (imm-cbool b)))
  (let ((erased ks2) (unique ak2) (erased sk)) (place-k ks ak n k cap lk lt))
  (let ((erased le)) (lt-succ n))
  (values bs2 ks2
    (LrC bs2 ks2 n b k L (lr-agr bs bs2 ks ks2 n n L lr (setnth-agr _ bs bs2 n n _ sb le) (setnth-agr _ ks ks2 n n _ sk le) le)
      (setnth-nth _ bs n _ bs2 sb) (setnth-nth _ ks n _ ks2 sk))
    (setnth-length _ bs n cap _ bs2 sb lb) (setnth-length _ ks n cap _ ks2 sk lk) ab2 ak2))

(def-fns _ $ (many grow : (erased Type A) (erased (List (Copy A)) xs) (subterm many (Array (Copy A) xs) a) (erased (Nat) cap) (erased (Length (Copy A) xs cap) l)
    (many (Nat) n c) (erased (Lt n (Succ cap)) le) (erased (Lt n (Succ c)) lc) (many A d)
    -> (erased (List (Copy A)) zs) (unique (Array (Copy A) zs) b) (erased (Agr (Copy A) xs zs n) g) (erased (Length (Copy A) zs c) lz))
  (let ((erased qs) (unique b0) (erased rp)) (array-make A c d))
  (let ((erased lq)) (repeat-length _ _ _ _ rp))
  (let ((erased ys) (erased fr)) (splice-range _ xs cap l (Zero) n n (AddZero n) le))
  (let ((erased old) (erased to)) (splice-range _ qs c lq (Zero) n n (AddZero n) lc))
  (let ((erased zs) (unique b2) (erased sp)) (array-blit-many _ _ _ ys old a (Zero) b0 (Zero) n fr to))
  (values zs b2 (splice-agr _ xs qs ys zs n fr sp) (splice-length _ qs ys zs (Zero) n c sp lq)))

(def-fns _ $ (many st-push : (erased (List (Rn)) L) (unique (St L) s) (many (Bool) b) (many (Nat) k) -> (unique (St (Cons (Rn) (MkRn b k) L)) s2 at s))
  (let-match unique s (MkSt _ bs ks n lr cap lb lk ab ak u))
  (let-match many (lt-dec n cap) (Yes _ _ _ _ lt)
    ((No _ _ _ _ _)
      (let ((many c) (erased ad)) (add n n))
      (let ((many c1)) (Succ c))
      (let ((erased lc)) (add-le-left n n c ad))
      (let ((erased le)) (lr-le bs ks n cap L lr lb))
      (let ((erased bs1) (unique ab1) (erased gb) (erased lb1)) (grow (Bool) bs (share ab) cap lb n c1 le (lt-weaken n c1 lc) (BFalse)))
      (let ((erased ks1) (unique ak1) (erased gk) (erased lk1)) (grow (Nat) ks (share ak) cap lk n c1 le (lt-weaken n c1 lc) 0))
      (let ((erased lr1)) (lr-agr bs bs1 ks ks1 n n L lr gb gk (lt-succ n)))
      (let ((erased bs2) (erased ks2) (erased lr2) (erased lb2) (erased lk2) (unique ab2) (unique ak2))
        (st-place L bs1 ks1 n lr1 c1 lb1 lk1 lc ab1 ak1 b k))
      (u _ bs2 ks2 (Succ n) lr2 c1 lb2 lk2 ab2 ak2)))
  (let ((erased bs2) (erased ks2) (erased lr2) (erased lb2) (erased lk2) (unique ab2) (unique ak2))
    (st-place L bs ks n lr cap lb lk lt ab ak b k))
  (u _ bs2 ks2 (Succ n) lr2 (at) cap lb2 lk2 (at) ab2 (at) ak2))

(def-fns _ $ (many st-list-go : (erased (List (Rn)) L R) (unique (St L) s) (subterm many (Nat) p) (erased (Sfx L R) sf) (erased (Length (Rn) R p) l)
    -> (many (List (Rn)) r) (erased (Eq (List (Rn)) r R) e) (unique (St L) s2 at s))
  (let ((many rd) (unique s1)) (st-rd L R s p sf l))
  (match many rd (((List (Rn)) r) ((Eq (List (Rn)) r R) e) ((St L) s2 at s1))
    ((SrNil) (values (Nil (Rn)) (Refl _ R) s1))
    ((SrCons b k R1)
      (let-match erased l (LengthCons _ _ _ p1 l1))
      (let-match many p (Succ pp))
      (let ((many r1) (erased e1) (unique s2)) (st-list-go L R1 s1 pp (SfC L R1 _ sf) l1))
      (let-match erased e1 (Refl _ _))
      (values (Cons _ (MkRn b k) r1) (Refl _ R) s2))))

(def-fns _ $ (many st-list : (erased (List (Rn)) L) (unique (St L) s) -> (many (List (Rn)) r) (erased (Eq (List (Rn)) r L) e) (unique (St L) s2 at s))
  (let ((many n) (erased l) (unique s1)) (st-len L s))
  (st-list-go L L s1 n (SfR L) l))

(def-fns _ $ (erased sfx-end : (erased (List (Rn)) L) (subterm erased (List (Rn)) R) (erased (Sfx L R) s) -> (erased (Sfx L (Nil (Rn))) r))
  (let-match erased R (Cons _ x R1) ((Nil _) s))
  (sfx-end L R1 (SfC L R1 x s)))

(def-fns _ $ (many st-load : (erased (List (Rn)) L) (unique (St L) s) (subterm many (List (Rn)) R) -> (unique (St R) s2 at s))
  (let-match many R (Cons _ rn R1) ((Nil _) (st-cut L R s 0 (sfx-end L L (SfR L)) (LengthNil _))))
  (let-match many rn (MkRn b k))
  (st-push R1 (notail $ st-load L s R1) b k))

(def-adts $ (Aq : ((Rq) e) -> Type)
  enum
  (many MkAq : (erased (List (Rn)) L R) (many (Nat) q) (many (Bool) h) (unique (St L) sl) (unique (St R) sr) -> (Aq (MkRq q L h R))))

(def-fns _ $ (many aq-rq : (erased (Rq) e) (unique (Aq e) a) -> (many e is e2) (unique (Aq e) a2 at a))
  (let-match unique a (MkAq L R q h sl sr u))
  (let ((many l) (erased el) (unique sl2)) (st-list L sl))
  (let ((many r) (erased er) (unique sr2)) (st-list R sr))
  (let-match erased el (Refl _ _))
  (let-match erased er (Refl _ _))
  (values (MkRq q l h r) (u L R q h (at) sl2 (at) sr2)))

(def-fns _ $ (many aq-load : (erased (Rq) e) (unique (Aq e) a) (many (Rq) e2) -> (unique (Aq e2) a2 at a))
  (let-match unique a (MkAq L R q h sl sr u))
  (let-match many e2 (MkRq q2 L2 h2 R2))
  (u L2 R2 q2 h2 (st-load L sl L2) (st-load R sr R2)))

(def-fns _ $ (many aq-new : -> (unique (Aq (MkRq (Zero) (Nil (Rn)) (BFalse) (Nil (Rn)))) a))
  (MkAq (Nil (Rn)) (Nil (Rn)) (Zero) (BFalse) (st-new 16) (st-new 16)))

(def-adts $ (As : ((List (Tr)) m) ((Conf) c0) -> Type)
  enum
  (many AsOk : (erased (List (Tr)) m) (erased (Conf) c0) (erased (Rq) e) (unique (Aq e) a) (erased (Rch m c0 e) ch) -> (As m c0))
  (many AsNo : (erased (List (Tr)) m) (erased (Conf) c0) (erased (Rq) e) (unique (Aq e) a) (erased (Rch m c0 e) ch) -> (As m c0)))

(def-fns _ $ (many aq-lift : (erased (Conf) c0) (erased (Rq) e) (unique (Aq e) a) (many (Rs l3 c0) r) -> (unique (As l3 c0) s))
  (match many r _
    ((RsOk _ _ e2 ch2) (AsOk l3 c0 e2 (aq-load e a e2) ch2))
    ((RsNo _ _ e2 ch2) (AsNo l3 c0 e2 (aq-load e a e2) ch2))))

(def-fns _ $ (many a-move9 : (erased (Conf) c0) (erased (Rq) e) (unique (Aq e) a) (erased (Rch l3 c0 e) ch) -> (unique (As l3 c0) s))
  (let ((many e1) (unique a1)) (aq-rq e a))
  (aq-lift c0 e a1 (c-move9 c0 e1 ch)))

(def-fns _ $ (many a10run : (erased (Conf) c0) (subterm many (Nat) fuel) (erased (Rq) e) (unique (Aq e) a) (erased (Rch l3 c0 e) ch)
    -> (many (Nat) left) (erased (Rq) e2) (unique (Aq e2) a2) (erased (Rch l3 c0 e2) ch2))
  (let-match many fuel (Succ f) ((Zero) (values fuel e a ch)))
  (let-match unique (a-move9 c0 e a ch) (AsOk _ _ e1 a1 ch1) ((AsNo _ _ e1 a1 ch1) (values fuel e1 a1 ch1)))
  (tail $ a10run c0 f e1 a1 ch1))

(def-fns _ $ (many amain : (many (String) in) -> (many (String) out))
  (let ((many n) (many _)) (tok in))
  (let ((many left) (erased e) (unique a) (erased _)) (a10run _ n _ (aq-new) (rch0 l3)))
  (let ((many e2) (unique _)) (aq-rq e a))
  (let ((many o) (erased _)) (flatten (RCat (show-cfg e2) (RCat (sp (RStr "LEFT") left) (RChar #\newline)))))
  o)
