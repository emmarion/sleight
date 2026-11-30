; expect: 0
(def-lvl L)
(let ((erased F)) (Fn L (many (Nat) a) -> (many (Nat) b)))
(let ((erased F)) (Fn L (many (Nat) a) -> (many (Nat) b)))
(let ((erased T)) (TyCtor ((Nat) n) -> Type))
(let ((erased T)) (TyCtor ((Nat) n) -> Type))
(let ((erased V)) (ValCtor (many (Nat) n) -> (List (Nat))))
(let ((erased V)) (ValCtor (many (Nat) n) -> (List (Nat))))
(Zero)
; warns: tests/shadow_covered_former_warn.sl:4:7: warning: declaration of `F` shadows a previous binder
; warns: tests/shadow_covered_former_warn.sl:3:7: note: shadowed binder is here
; warns: tests/shadow_covered_former_warn.sl:4:7: note: using `_` here instead would be equivalent
; warns: tests/shadow_covered_former_warn.sl:6:7: warning: declaration of `T` shadows a previous binder
; warns: tests/shadow_covered_former_warn.sl:5:7: note: shadowed binder is here
; warns: tests/shadow_covered_former_warn.sl:6:7: note: using `_` here instead would be equivalent
; warns: tests/shadow_covered_former_warn.sl:8:7: warning: declaration of `V` shadows a previous binder
; warns: tests/shadow_covered_former_warn.sl:7:7: note: shadowed binder is here
; warns: tests/shadow_covered_former_warn.sl:8:7: note: using `_` here instead would be equivalent
