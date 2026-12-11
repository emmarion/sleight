; error: `def-fns` cannot capture `__1` at unique
(def-lvl L)
(def-fns _ $ (many test : (erased (TyCtor -> Type) T) (erased (ValCtor -> (T)) C)
    (unique (Matchable enum T (many C)) m) ->
    (many (Fn L -> (unique (Matchable enum T (many C)) r)) f))
  (open-adt unique m)
  (def-fns L $ (many steal : -> (unique (Matchable enum T (many C)) r))
    (matchable-of T))
  steal)
(Zero)
