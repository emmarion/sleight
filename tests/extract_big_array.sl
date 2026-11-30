; An array constant of 200000 elements, extracted and read by compiled code.
; externs: only
(let ((erased xs) (unique a) (erased p)) (array-make _ (nat-mul 200 1000) 7))
(let ((many s)) (share a))
(def-fns _ $ (many main : -> (many (Nat) n))
  (let ((many len) (erased _)) (array-length-many _ _ s))
  len)
main
; expect: 200000
