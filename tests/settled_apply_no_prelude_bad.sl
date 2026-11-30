; prelude: none
; error: `settled-ty-apply` needs the prelude's `Mult`, which `--no-prelude` leaves out
(def-adts $ (B : -> Type) enum (many T : -> (B)))
(let ((many x)) (T))
(let ((many h)) (settled-ty-apply x x x))
