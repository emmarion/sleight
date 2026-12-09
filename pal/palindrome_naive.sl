; Load after pal/palindrome_relations.sl (the standard prelude is enough).
; Example run (includes runtime examples):
;   opam exec -- dune exec bin/main.exe -- pal/palindrome_relations.sl \
;     pal/palindrome_naive.sl tests/palindrome_naive.sl
;
; longest-palindrome : xs -> n, erased (LongestPalindrome xs n)
; Bind the results with:
;   (let (many n) (erased correct) (longest-palindrome xs))
; Tries lengths from length(xs) down to zero, checking every window.
; Peeling the last element costs linear time, so a palindrome check costs
; O(k^2) and the whole search is O(n^4), counting Nat comparisons as O(1).
; With source-model/unbounded Nat comparisons, their cost is additional.
; All certificates and the list of windows are erased. No fuel, axioms,
; reflection assertions, or changes to the specification are needed.

(def-fns _ $ (many pal-length-from : (subterm many (List (Nat)) xs) (many (Nat) j) ->
    (many (Nat) len) (erased (Nat) l) (erased (PalLength (Nat) xs l) p) (erased (Add j l len) s))
  (let-match many xs (Cons _ x rest) ((Nil _) (values j (Zero) (PalLNil _) (add-zero-right j))))
  (let ((many len) (erased l1) (erased p1) (erased s1)) (tail $ pal-length-from rest (Succ j)))
  (values len (Succ l1) (PalLCons _ x _ _ p1) (add-unshift j l1 len s1)))

(def-fns _ $ (many pal-length : (many (List (Nat)) xs) ->
    (many (Nat) n) (erased (PalLength (Nat) xs n) p))
  (let ((many n) (erased _) (erased p) (erased s)) (pal-length-from xs (Zero)))
  (let-match erased s (AddZero _))
  (values n p))

(def-adts
  ((PalFrames : ((List (Nat)) cur) ((Nat) m) ((List (Nat)) xs) ((Nat) n) -> Type) enum
    (many PalFrTop : (erased (List (Nat)) xs) (erased (Nat) n) -> (PalFrames xs n xs n))
    (many PalFrPush : (many (Nat) x) (erased (List (Nat)) cur) (erased (Nat) m)
      (erased (List (Nat)) xs) (erased (Nat) n)
      (many (PalFrames (Cons (Nat) x cur) (Succ m) xs n) up) -> (PalFrames cur m xs n))))

(def-fns _ $ (many pal-unsnoc-up : (erased (List (Nat)) cur) (erased (Nat) m)
    (erased (List (Nat)) xs) (erased (Nat) n) (subterm many (PalFrames cur m xs n) fr)
    (many (List (Nat)) inner) (many (Nat) last) (erased (PalLength (Nat) inner m) ilen)
    (erased (PalConcat (Nat) inner (Cons (Nat) last (Nil (Nat))) cur) cat) ->
    (many (List (Nat)) whole) (many (Nat) end)
    (erased (PalLength (Nat) whole n) wlen)
    (erased (PalConcat (Nat) whole (Cons (Nat) end (Nil (Nat))) xs) wcat))
  (let-match many fr (PalFrPush x _ _ _ _ up) ((PalFrTop _ _) (values inner last ilen cat)))
  (tail $ pal-unsnoc-up _ _ _ _ up (Cons _ x inner) last
    (PalLCons _ x _ _ ilen) (PalCatCons _ x _ _ _ cat)))

(def-fns _ $ (many pal-unsnoc-go : (subterm many (List (Nat)) cur) (erased (Nat) m)
    (erased (PalLength (Nat) cur (Succ m)) len) (erased (List (Nat)) xs) (erased (Nat) n)
    (many (PalFrames cur m xs n) fr) ->
    (many (List (Nat)) inner) (many (Nat) last)
    (erased (PalLength (Nat) inner n) ilen)
    (erased (PalConcat (Nat) inner (Cons (Nat) last (Nil (Nat))) xs) cat))
  (let-match many cur (Cons _ x rest) (absurd (Nil _) len))
  (let-match erased len (PalLCons _ _ _ _ plen))
  (let-match many rest (Cons _ _ _)
    ((Nil _)
      (let-match erased plen (PalLNil _))
      (tail $ pal-unsnoc-up _ _ _ _ fr (Nil _) x (PalLNil _) (PalCatNil _ _))))
  (let-match erased plen (PalLCons _ _ _ k2 _))
  (tail $ pal-unsnoc-go rest k2 plen xs n (PalFrPush x rest k2 xs n fr)))

; Remove the last element of a nonempty list. The length certificate
; supplies the strict decrease for the later onion-peeling recursion.
(def-fns _ $ (many pal-unsnoc : (subterm many (List (Nat)) xs)
    (erased (Nat) n) (erased (PalLength (Nat) xs (Succ n)) len) ->
    (many (List (Nat)) inner) (many (Nat) last)
    (erased (PalLength (Nat) inner n) ilen)
    (erased (PalConcat (Nat) inner (Cons (Nat) last (Nil (Nat))) xs) cat))
  (tail $ pal-unsnoc-go xs n len xs n (PalFrTop xs n)))

(def-adts
  ((PalDecision : ((List (Nat)) xs) -> Type) enum
    (many PalYes : (erased (List (Nat)) xs)
      (erased (Palindrome (Nat) xs) p) -> (PalDecision xs))
    (many PalNo : (erased (List (Nat)) xs)
      (erased (NotPalindrome xs) p) -> (PalDecision xs))))

(def-adts
  ((PalNest : ((List (Nat)) inner) ((List (Nat)) xs) -> Type) enum
    (many PalNestTop : (erased (List (Nat)) xs) -> (PalNest xs xs))
    (many PalNestIn : (erased (Nat) x) (erased (List (Nat)) inner withx xs)
      (erased (PalConcat (Nat) inner (Cons (Nat) x (Nil (Nat))) withx) cat)
      (many (PalNest (Cons (Nat) x withx) xs) up) -> (PalNest inner xs))))

(def-fns _ $ (many pal-decide-up : (erased (List (Nat)) inner xs)
    (subterm many (PalNest inner xs) nest) (many (PalDecision inner) d) ->
    (many (PalDecision xs) decision))
  (let-match many nest (PalNestIn x _ _ _ cat up) ((PalNestTop _) d))
  (tail $ pal-decide-up _ _ up (match many d _
    ((PalYes _ p) (PalYes _ (PalWrap _ x _ _ p cat)))
    ((PalNo _ p) (PalNo _ (NotPalInner x _ _ cat p))))))

(def-fns _ $ (many pal-decide-go : (subterm erased (Nat) n)
    (many (List (Nat)) cur) (erased (PalLength (Nat) cur n) len)
    (erased (List (Nat)) xs) (many (PalNest cur xs) nest) ->
    (many (PalDecision xs) decision))
  (let-match many cur (Cons _ x rest)
    ((Nil _) (tail $ pal-decide-up _ _ nest (PalYes cur (PalNil _)))))
  (let-match erased len (PalLCons _ _ _ _ plen))
  (let-match many rest (Cons _ _ _)
    ((Nil _) (tail $ pal-decide-up _ _ nest (PalYes cur (PalOne _ x)))))
  (let-match erased plen (PalLCons _ _ _ k2 _))
  (let ((many inner) (many last) (erased ilen) (erased cat))
    (pal-unsnoc rest k2 plen))
  (let-match many (nat-cmp x last) (CEq _ _ _)
    ((CLt _ _ _ _ lt)
      (tail $ pal-decide-up _ _ nest
        (PalNo cur (NotPalEnds x last _ _ cat (ApartLt _ _ lt)))))
    ((CGt _ _ _ _ gt)
      (tail $ pal-decide-up _ _ nest
        (PalNo cur (NotPalEnds x last _ _ cat (ApartGt _ _ gt))))))
  (tail $ pal-decide-go k2 inner ilen xs (PalNestIn x inner rest xs cat nest)))

(def-fns _ $ (many pal-decide : (subterm erased (Nat) n)
    (many (List (Nat)) xs) (erased (PalLength (Nat) xs n) len) ->
    (many (PalDecision xs) decision))
  (tail $ pal-decide-go n xs len xs (PalNestTop xs)))

; Either take a complete window with its length, or certify that the
; suffix is too short. No partial window is ever tested as a full one.
(def-adts
  ((PalTake : ((Nat) n) ((List (Nat)) xs) -> Type) enum
    (many PalTaken : (erased (Nat) n) (erased (List (Nat)) xs)
      (many (List (Nat)) w) (erased (Take (Nat) n xs w) tk)
      (erased (PalLength (Nat) w n) len) -> (PalTake n xs))
    (many PalShort : (erased (Nat) n) (erased (List (Nat)) xs)
      (erased (Nat) len) (erased (PalLength (Nat) xs len) p)
      (erased (Lt len n) short) -> (PalTake n xs))))

(def-fns _ $ (many pal-take-up : (erased (List (Nat)) cur) (erased (Nat) m)
    (erased (List (Nat)) xs) (erased (Nat) n) (subterm many (PalFrames cur m xs n) fr)
    (many (PalTake m cur) taken) -> (many (PalTake n xs) result))
  (let-match many fr (PalFrPush x _ _ _ _ up) ((PalFrTop _ _) taken))
  (tail $ pal-take-up _ _ _ _ up (match many taken _
    ((PalTaken _ _ w tk len)
      (PalTaken _ _ (Cons _ x w) (TakeSucc _ _ x _ _ tk) (PalLCons _ x _ _ len)))
    ((PalShort _ _ _ p short)
      (PalShort _ _ _ (PalLCons _ x _ _ p) (LtS _ _ short))))))

(def-fns _ $ (many pal-take-go : (subterm many (Nat) m) (many (List (Nat)) cur)
    (erased (List (Nat)) xs) (erased (Nat) n) (many (PalFrames cur m xs n) fr) ->
    (many (PalTake n xs) result))
  (let-match many m (Succ k)
    ((Zero) (tail $ pal-take-up _ _ _ _ fr (PalTaken m cur (Nil _) (TakeZero _ cur) (PalLNil _)))))
  (let-match many cur (Cons _ x rest)
    ((Nil _) (tail $ pal-take-up _ _ _ _ fr (PalShort m cur (Zero) (PalLNil _) (LtZ k)))))
  (tail $ pal-take-go k rest xs n (PalFrPush x rest k xs n fr)))

(def-fns _ $ (many pal-take : (subterm many (Nat) n)
    (many (List (Nat)) xs) -> (many (PalTake n xs) result))
  (tail $ pal-take-go n xs xs n (PalFrTop xs n)))

(def-adts
  ((PalWindowsDecision : ((List (List (Nat))) xss) -> Type) enum
    (many PalFound : (erased (List (List (Nat))) xss)
      (erased (Exists (List (Nat)) NatPalindrome xss) p) -> (PalWindowsDecision xss))
    (many PalAbsent : (erased (List (List (Nat))) xss)
      (erased (All (List (Nat)) NotPalindrome xss) p) -> (PalWindowsDecision xss))))

(def-adts
  ((PalWinFrames : ((Nat) k) ((List (Nat)) cur) ((List (Nat)) xs) -> Type) enum
    (many PalWinTop : (erased (Nat) k) (erased (List (Nat)) xs) -> (PalWinFrames k xs xs))
    (many PalWinPush : (erased (Nat) k) (erased (Nat) x) (erased (List (Nat)) rest xs w)
      (erased (Take (Nat) (Succ k) (Cons (Nat) x rest) w) tk) (many (PalDecision w) d)
      (many (PalWinFrames k (Cons (Nat) x rest) xs) up) -> (PalWinFrames k rest xs))))

(def-fns _ $ (many pal-windows-up : (erased (Nat) k) (erased (List (Nat)) cur xs)
    (subterm many (PalWinFrames k cur xs) fr) (erased (List (List (Nat))) ws)
    (erased (Windows (Nat) (Succ k) cur ws) wins) (many (PalWindowsDecision ws) result) ->
    (erased (List (List (Nat))) xss)
    (erased (Windows (Nat) (Succ k) xs xss) windows)
    (many (PalWindowsDecision xss) decision))
  (let-match many fr (PalWinPush _ x rest _ w tk d up) ((PalWinTop _ _) (values ws wins result)))
  (let ((erased xss)) (Cons _ w ws))
  (tail $ pal-windows-up k (Cons _ x rest) xs up xss (WinStep _ _ x rest w tk ws wins)
    (match many d (((PalWindowsDecision xss) r))
      ((PalYes _ p)
        (PalFound xss (ExHere _ NatPalindrome w ws (IsNatPalindrome w p))))
      ((PalNo _ p)
        (match many result _
          ((PalFound _ found)
            (PalFound xss (ExThere _ NatPalindrome w ws found)))
          ((PalAbsent _ absent)
            (PalAbsent xss (AllCons _ NotPalindrome w ws p absent))))))))

(def-fns _ $ (many pal-windows-go : (many (Nat) k) (subterm many (List (Nat)) cur)
    (erased (List (Nat)) xs) (many (PalWinFrames k cur xs) fr) ->
    (erased (List (List (Nat))) xss)
    (erased (Windows (Nat) (Succ k) xs xss) windows)
    (many (PalWindowsDecision xss) decision))
  (let-match many (pal-take (Succ k) cur) (PalTaken _ _ w tk len)
    ((PalShort _ _ len p short)
      (tail $ pal-windows-up k cur xs fr (Nil _) (WinStop _ _ cur len p short)
        (PalAbsent (Nil _) (AllNil _ NotPalindrome)))))
  (let-match erased tk (TakeSucc _ _ _ _ _ _))
  (let-match many cur (Cons _ x rest))
  (tail $ pal-windows-go k rest xs (PalWinPush k x rest xs w tk (pal-decide _ w len) fr)))

; Build the specification's Windows and All/Exists together. The runtime
; result is just the decision tag; xss and both certificates are erased.
(def-fns _ $ (many pal-windows : (many (Nat) k)
    (subterm many (List (Nat)) xs) ->
    (erased (List (List (Nat))) xss)
    (erased (Windows (Nat) (Succ k) xs xss) windows)
    (many (PalWindowsDecision xss) decision))
  (tail $ pal-windows-go k xs xs (PalWinTop k xs)))

; Zero has one empty window at each suffix, including the empty suffix.
(def-fns _ $ (erased pal-zero-windows : (subterm erased (List (Nat)) xs) ->
    (erased (List (List (Nat))) xss)
    (erased (Windows (Nat) (Zero) xs xss) windows)
    (erased (Exists (List (Nat)) NatPalindrome xss) found))
  (let-match erased xs (Cons _ x rest)
    ((Nil _)
      (values (Cons _ (Nil _) (Nil _))
        (WinEmpty _)
        (ExHere _ NatPalindrome (Nil _) (Nil _)
          (IsNatPalindrome (Nil _) (PalNil _))))))
  (let ((erased ws) (erased wins) (erased _)) (pal-zero-windows rest))
  (values (Cons _ (Nil _) ws)
    (WinStep _ (Zero) x rest (Nil _) (TakeZero _ xs) ws wins)
    (ExHere _ NatPalindrome (Nil _) ws
      (IsNatPalindrome (Nil _) (PalNil _)))))

; The invariant says all lengths above n have already been ruled out.
(def-fns _ $ (many pal-search : (many (List (Nat)) xs)
    (subterm many (Nat) n) (erased (NoLargerPalindrome xs n) above) ->
    (many (Nat) answer) (erased (LongestPalindrome xs answer) correct))
  (match many n _
    ((Zero)
      (let ((erased ws) (erased wins) (erased found)) (pal-zero-windows xs))
      (values (Zero) (IsLongest xs (Zero) ws wins found above)))
    ((Succ k)
      (let ((erased ws) (erased wins) (many decision)) (pal-windows k xs))
      (match many decision _
        ((PalFound _ found) (values n (IsLongest xs n ws wins found above)))
        ((PalAbsent _ absent)
          (tail $ pal-search xs k (NoLargerStep xs k (NoPal xs n ws wins absent) above)))))))

(def-fns _ $ (many longest-palindrome : (many (List (Nat)) xs) ->
    (many (Nat) n) (erased (LongestPalindrome xs n) correct))
  (let ((many len) (erased p)) (pal-length xs))
  (pal-search xs len (NoLargerDone xs len len p (lt-succ len))))
