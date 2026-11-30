; error: unique value `<**>` has conflicting non-erased uses
(def-fns _ $ (many f : (erased (TyCtor -> Type) T) (erased (ValCtor -> (T)) C)
    (unique (Matchable enum T (many C)) m) ->
    (unique (Matchable enum T (many C)) a) (unique (Matchable enum T (many C)) b))
  (open-adt unique m)
  (values (matchable-of T) (matchable-of T)))
