; externs: only
; expect: (E17)
(def-adts $ (E : -> Type) enum
  (many E0 : -> (E)) (many E1 : -> (E)) (many E2 : -> (E)) (many E3 : -> (E))
  (many E4 : -> (E)) (many E5 : -> (E)) (many E6 : -> (E)) (many E7 : -> (E))
  (many E8 : -> (E)) (many E9 : -> (E)) (many E10 : -> (E)) (many E11 : -> (E))
  (many E12 : -> (E)) (many E13 : -> (E)) (many E14 : -> (E)) (many E15 : -> (E))
  (many E16 : -> (E)) (many E17 : -> (E)))
(def-lvl L)
(let ((many n)) 17)

(def-fns _ $ (many mk : -> (many (E) g) (erased (Eq (E) g (E17)) eq)
    (many (Fn L -> (many (E) r at g) (erased (Eq (E) r (E17)) req)) f) (erased (AtFn _ f) af))
  (let ((many g)) (E17))
  (def-fns L $ (many at f : -> (many (E) r at g) (erased (Eq (E) r (E17)) req))
    (values (E17) (Refl (E) (E17))))
  (values g (Refl (E) (E17)) f (at-fn-of f)))

(def-fns _ $ (many get-e : -> (many (E) r))
  (let ((erased g) (erased eq) (many f) (erased af)) (mk))
  (let-match erased eq (Refl _ _))
  (slot-tag g)
  (open-at-fn af)
  (let ((many c) (erased _)) (f))
  c)

(get-e)
