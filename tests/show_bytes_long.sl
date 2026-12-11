; A final byte string printed through its model's spine, which is longer than the heap that holds it.
(let-match many #\a (MkChar u))
(let ((erased _) (unique b) (erased _)) (bytes-make 20000 u))
(share b)
; expect: (BCons _ (MkU8 97 _) $ <**>$ BCons _ (MkU8 97 _) $ BNil)
