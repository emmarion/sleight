; expect: 42
(def-adts $ (Box : -> Type)
  enum
  (many MkBox : (many (Nat) n) -> (Box)))
(def-fns _ $ (many hide-box : (many (Nat) n) ->
    (erased (TyCtor -> Type) T)
    (erased (ValCtor (many (Nat) k) -> (T)) C)
    (many (Matchable enum T (many C)) m)
    (many (T) x))
  (values Box MkBox (matchable-of Box) (MkBox n)))
(let ((erased T) (erased C) (many m) (many x)) (hide-box 42))
(open-adt many m)
(comptime-match many x (C n))
n
