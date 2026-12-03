; error: declared `unique`, used at many without `share`
(def-fns _ $ (many f : (erased (TyCtor -> Type) T) (erased (ValCtor -> (T)) C) (unique (Matchable enum T (many C)) m) (many (T) x) -> (many (Nat) n))
  (open-adt unique m)
  (match many x (((Nat) _))
    ((C) 0)))
0
