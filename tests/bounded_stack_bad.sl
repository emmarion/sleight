; prelude: none
; bounded-stack: error
; error: same-level call to `count` is not a tail call (--bounded-stack)
; Under --bounded-stack error a same-level call outside tail position is refused, marked `notail` or not.
(def-adts $ (Nat : -> Type)
  enum
  (many Zero : -> (Nat))
  (many Succ : (many (Nat) pred) -> (Nat)))
(def-fns _ $ (many count : (subterm many (Nat) n) -> (many (Nat) r))
  (let-match many n (Succ k) ((Zero) (Zero)))
  (Succ $ count k))
(count (Succ (Zero)))
