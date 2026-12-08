; prelude: none
; bounded-stack: warn
; expect: (Succ $ Succ $ Succ $ Succ $ Zero)
; Under --bounded-stack warn each same-level call outside tail position warns, marked `notail` or not; a tail
; call, marked or not, a lower-level call, a skipped call of an at-function, and an erased call do not.
(def-adts $ (Nat : -> Type)
  enum
  (many Zero : -> (Nat))
  (many Succ : (many (Nat) pred) -> (Nat)))
(def-fns _
  ((erased twice : (subterm erased (Nat) n) -> (erased (Nat) r))
    (let-match erased n (Succ k) ((Zero) (Zero)))
    (Succ $ Succ $ twice k))
  ((many at skip : (subterm many (Nat) n) -> (many (Nat) r at n))
    (let-match many n (Succ k) ((Zero) n))
    (let ((many _)) (skip k))
    n)
  ((many count : (subterm many (Nat) n) -> (many (Nat) r))
    (let-match many n (Succ k) ((Zero) (Zero)))
    (let ((erased _)) (twice k))
    (let ((many _)) (skip k))
    (Succ $ notail $ count k))
  ((many count2 : (subterm many (Nat) n) (many (Nat) acc) -> (many (Nat) r))
    (let-match many n (Succ k) ((Zero) acc))
    (Succ $ count2 k acc))
  ((many down : (subterm many (Nat) n) -> (many (Nat) r))
    (let-match many n (Succ k) ((Zero) (Zero)))
    (down k)))
(def-fns _ $ (many top : (many (Nat) n) -> (many (Nat) r))
  (count2 n $ count2 (down n) $ count n))
(top (Succ (Succ (Zero))))
; warns: tests/bounded_stack_warn.sl:22:20: warning: same-level call to `count` is not a tail call (--bounded-stack)
; warns: tests/bounded_stack_warn.sl:25:11: warning: same-level call to `count2` is not a tail call (--bounded-stack)
; warns: tests/bounded_stack_warn.sl:28:5: warning: same-level call to `down` is unmarked; mark it `tail`
