;! file "a\x01b\x02c\x03d\x04e"
(compile-warn "w\x01x\x03y")
(let ((many x)) unbound-here)
; warns: a\x01b\x02c\x03d\x04e:1:1: warning: w<**>y
; error: a\x01b\x02c\x03d\x04e:2:17: error: unbound name `unbound-here`
