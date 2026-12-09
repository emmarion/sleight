; needs: ../pal/palindrome_relations ../pal/palindrome_naive
; expect: (Cons _ 0 $ Cons _ 1 $ Cons _ 2 $ Cons _ 1 $ Cons _ 3 $ Cons _ 4 $ Cons _ 1 $ Cons _ 2 $ Cons _ 3 $ Cons _ 2 $ Cons _ 5 $ Cons _ 5 $ Cons _ 5 $ Cons _ 6 $ Cons _ 1 $ Cons _ 3 $ Cons _ 5 $ Nil _)
; The nullary main makes these runtime checks in extracted programs too.
; Covers empty/singleton, odd/even, unequal outer/inner ends, ties, repeated
; elements, and longest windows at the beginning, middle, and end.

(def-fns _ $ (many pal-test-nats : (subterm many (String) s) (many (List (Nat)) acc) ->
    (many (List (Nat)) xs))
  (let-match many s (SCons ch rest)
    ((SNil) (let ((many xs) (erased _)) (list-reverse _ acc)) xs))
  (let-match many ch (MkChar byte))
  (let-match many byte (MkU8 n _))
  (tail $ pal-test-nats rest (Cons (Nat) n acc)))

(def-fns _ $ (many pal-test-length : (many (String) s) -> (many (Nat) n))
  (let ((many xs)) (pal-test-nats s (Nil _)))
  (let ((many (Nat) n) (erased (LongestPalindrome xs n) _))
    (longest-palindrome xs))
  n)

(def-fns _ $ (many pal-test-main : -> (many (List (Nat)) answers))
  $ Cons _ (pal-test-length "") $
  Cons _ (pal-test-length "a") $
  Cons _ (pal-test-length "aa") $
  Cons _ (pal-test-length "ab") $
  Cons _ (pal-test-length "aba") $
  Cons _ (pal-test-length "abba") $
  Cons _ (pal-test-length "abca") $
  Cons _ (pal-test-length "aabca") $
  Cons _ (pal-test-length "babad") $
  Cons _ (pal-test-length "cbbd") $
  Cons _ (pal-test-length "abcbaq") $
  Cons _ (pal-test-length "qabcbaz") $
  Cons _ (pal-test-length "qabcba") $
  Cons _ (pal-test-length "aaaaaa") $
  Cons _ (pal-test-length "abcdef") $
  Cons _ (pal-test-length "abacdfgdcaba") $
  Cons _ (pal-test-length "abcxyzyxdef") $
  Nil (Nat))

pal-test-main
