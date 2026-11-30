; A run-position constant holding arrays of 1000 distinct lengths, extracted and read by compiled code.
; externs: only
(def-adts $ (SomeArray : -> Type)
  enum
  (many MkSomeArray : (many (Nat) n) (many (Nat) x) (erased (List (Copy (Nat))) xs) (erased (Repeat (Copy (Nat)) n (MkCopy (Nat) x) xs) p)
     (many (Array (Copy (Nat)) xs) a) -> (SomeArray)))

(def-fns _ $ (many build : (subterm many (Nat) n) (many (List (SomeArray)) acc) -> (many (List (SomeArray)) r))
  (let-match many n (Succ k) ((Zero) acc))
  (let ((erased xs) (unique a) (erased p)) (array-make _ k k))
  (tail $ build k (Cons _ (MkSomeArray k k xs p (share a)) acc)))

(let ((many as)) (build 1000 (Nil _)))

(def-fns _ $ (many first : (many (SomeArray) sa) -> (many (Nat) x))
  (let-match many sa (MkSomeArray n _ _ p a))
  (let-match many n (Succ _) ((Zero) 0))
  (let-match erased p (RepeatCons _ _ _ _ _))
  (let-match many (array-get-many _ _ a (Zero) _ (NthHere _ _ _)) (MkCopy _ x))
  x)

(def-fns _ $ (many total : (subterm many (List (SomeArray)) l) (many (Nat) acc) -> (many (Nat) n))
  (let-match many l (Cons _ sa rest) ((Nil _) acc))
  (let-match many sa (MkSomeArray _ _ _ _ a))
  (let ((many len) (erased _)) (array-length-many _ _ a))
  (tail $ total rest (nat-add acc $ nat-add len $ first sa)))

(def-fns _ $ (many main : -> (many (Nat) n))
  (total as 0))

main
; expect: 999000
