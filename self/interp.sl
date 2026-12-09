; self/interp.sl -- the compiler's --interpret mode: a program's final values performed by slc itself in
; place of being written out as OCaml (lib/program.ml's consume). A final Program is walked one step at a
; time: each Continue becomes a step of slc's own Program, which applies the program's continuation with
; self/eval.sl's apply to slc's own world, a world-do the evaluator meets performing its request with it and
; putting the answer into the compile-time store; a plain value, a thunk's result and a String -> String
; function's output are printed through the compile-time printer. The interpreted program's arguments follow
; a "--" among slc's own.


; ---- Reading a value out: a String or a U8's Nat held under the FFI, the printed form of any value, and the
; message of an error block, which the interpreter returns where the reference raises (self/README.md).

(def-fns _ $ (many final-text : (erased (Hist Block) hs) (many (Heap hs) hp) (many (Ref Block hs) v) (many (Env) env) (many (Term) ty) -> (many (Maybe $ String) s))
  (let-match many (named-final _ (heap-store _ hp) v) (None _) ((Some _ text) (Some _ text)))
  (match many (show-value _ hp v env ty) _ ((Some _ rope) (Some _ $ rope-str rope)) ((None _) (None _))))

; ---- The compiler's command-line flags (self/main.sl).
; The flags slc takes alone, and those taking the argument after them.
(def-fns _ $ (many switches : -> (many (List $ String) r))
  (Cons _ "--no-prelude" $ Cons _ "--no-templates" $ Cons _ "--interpret" $ Cons _ "--no-env" $ Cons _ "--no-exec" $ Cons _ "--no-native" $ Cons _ "--first-error" $ Cons _ "--no-shape-note" $ Cons _ "--warnings-as-errors" $ Cons _ "--warn-unused" $ Cons _ "--fn-same" $ Cons _ "--byte" $ Nil _))

(def-fns _ $ (many valued : -> (many (List $ String) r))
  (Cons _ "--build" $ Cons _ "--confine-read" $ Cons _ "--confine-write" $ Cons _ "--comptime-unconfine" $ Cons _ "--confine-output-bytes" $ Cons _ "--hints" $ Cons _ "--eval-fuel" $ Cons _ "--inline" $ Cons _ "--goal" $ Cons _ "--bounded-stack" $ Nil _))

; The flags among the arguments, in any order, the last given first and a switch's value "", and the files in order.
(def-fns _ $ (many read-flags : (subterm many (List $ String) args) (many (List $ Pair (String) $ String) flags) (many (List $ String) files)
    -> (many (Result $ Pair (List $ Pair (String) $ String) $ List $ String) r))
  (let-match many args (Cons _ a rest) ((Nil _) (Ok _ $ MkPair _ _ flags $ list-rev _ files)))
  (let-match many (list-mem-str (switches) a) (BFalse) ((BTrue) (tail $ read-flags rest (Cons _ (MkPair _ _ a "") flags) files)))
  (let-match many (list-mem-str (valued) a) (BFalse)
    ((BTrue) (match many rest _
      ((Nil _) (Fail _ $ str-cat a " needs a value"))
      ((Cons _ v more) (tail $ read-flags more (Cons _ (MkPair _ _ a v) flags) files)))))
  (let-match many (str-starts "--" a) (BFalse) ((BTrue) (Fail _ $ str-cat "unknown flag " a)))
  (tail $ read-flags rest flags $ Cons _ a files))

(def-fns _ $ (many flag-value : (subterm many (List $ Pair (String) $ String) flags) (many (String) f) -> (many (Maybe $ String) r))
  (let-match many flags (Cons _ p rest) ((Nil _) (None _)))
  (let-match many p (MkPair _ _ g v))
  (match many (str-eqb f g) _ ((BTrue) (Some _ v)) ((BFalse) (tail $ flag-value rest f))))

(def-fns _ $ (many flag-values : (subterm many (List $ Pair (String) $ String) flags) (many (String) f) (many (List $ String) acc) -> (many (List $ String) r))
  (let-match many flags (Cons _ p rest) ((Nil _) acc))
  (let-match many p (MkPair _ _ g v))
  (tail $ flag-values rest f $ match many (str-eqb f g) (((List $ String) _)) ((BTrue) (Cons _ v acc)) ((BFalse) acc)))

(def-fns _ $ (many has-flag : (many (List $ Pair (String) $ String) flags) (many (String) f) -> (many (Bool) r))
  (is-some _ $ flag-value flags f))

; ---- The levels of the compiler's own Program (self/main.sl), and the codes it exits with.

(def-fns _ $ (many say-to : (many (Bool) err) (many (String) s) (unique (World) w at vacant-slot) -> (unique (World) w2 at w))
  (let ((unique w1) (many _)) (world-do _ w $ match many err (((Request $ Unit) _)) ((BTrue) (WriteErr s)) ((BFalse) (WriteOut s))))
  w1)

(def-fns _ $ (many failed-with : (erased (Level) L) (many (U8) code) (many (String) m) (unique (World) w at vacant-slot) -> (unique (World) w2 at w) (unique (Program L) p))
  (values (say-to (BTrue) (str-cat3 "slc: " m "\n") w) (Exit L code)))

(def-lvl util-lvl)
(def-lvl interp-lvl)
(def-lvl finals-lvl)
(def-lvl run-lvl)
(def-lvl compile-lvl)
(def-lvl slc-lvl)
(def-lvl start-lvl)
(def-lvl io-lvl)

(let ((many zero-below-modulus)) $ lt-dec 0 u8-modulus)
(comptime-match many zero-below-modulus (Yes _ _ ok-a ok-b ok-lt))
(let ((many exit-ok)) $ MkU8 0 ok-lt)
(let ((many one-below-modulus)) $ lt-dec 1 u8-modulus)
(comptime-match many one-below-modulus (Yes _ _ fail-a fail-b fail-lt))
(let ((many exit-fail)) $ MkU8 1 fail-lt)
(let ((many two-below-modulus)) $ lt-dec 2 u8-modulus)
(comptime-match many two-below-modulus (Yes _ _ build-a build-b build-lt))
(let ((many exit-ocamlopt)) $ MkU8 2 build-lt)
(let ((many three-below-modulus)) $ lt-dec 3 u8-modulus)
(comptime-match many three-below-modulus (Yes _ _ tool-a tool-b tool-lt))
(let ((many exit-toolchain)) $ MkU8 3 tool-lt)

(def-fns util-lvl $ (many runtime-error : (many (String) m) (unique (World) w at vacant-slot) -> (unique (World) w2 at w) (unique (Program io-lvl) p))
  (values (say-to (BTrue) (str-cat3 "slc: runtime error: " m "\n") w) (Exit _ exit-fail)))

(let ((many out-of-fuel)) "out of fuel")

(def-fns util-lvl $ (many heap-crash : (erased (Hist Block) hs) (many (Heap hs) hp) -> (many (Maybe $ String) m))
  (match many hp _ ((MkHeap _ _ _ _ c) c)))

(def-fns util-lvl $ (many answer-ctors : (many (Env) env) (subterm many (List $ String) names) (many (List $ Ctor) acc) -> (many (List $ Ctor) cs))
  (let-match many names (Cons _ n rest) ((Nil _) (list-rev _ acc)))
  (tail $ answer-ctors env rest $ match many (prelude-adt env n) (((List $ Ctor) _)) ((Some _ a) (list-rev-onto _ (adt-ctors a) acc)) ((None _) acc)))

; ---- The Program walk: each Continue step of the program becomes one of slc's, applying the program's
; continuation with self/eval.sl's apply to slc's own world, which a world-do it meets performs.

(def-fns interp-lvl $ (many interp-program : (many (Nat) fuel) (many (List $ Ctor) pcs) (many (Performer (ElabWorld) 0 0) pf) (erased (Hist Block) hs) (many (Heap hs) hp) (many (Ref Block hs) v) (unique (World) w at vacant-slot) -> (unique (World) w2 at w) (unique (Program io-lvl) p))
  (let-match many (heap-crash _ hp) (None _) ((Some _ m) (runtime-error m w)))
  (let ((erased _) (many hp1) (erased le1) (many i) (many fields)) (destruct _ hp (pctor pcs "Exit") v))
  (let ((many f0)) (field-at _ fields 0 (widen-ref _ _ le1 v)))
  (let-match many (headed-by i $ pctor pcs "Continue") (BTrue)
    ((BFalse)
      (let ((many n)) (heap-nat _ hp1 f0))
      (match many (lt-dec n u8-modulus) _
        ((Yes _ _ _ _ p) (values w (Exit _ (MkU8 n p))))
        ((No _ _ _ _ _) (values w (Exit _ exit-fail))))))
  (def-unique io-lvl $ (unique step : (unique (World) u at vacant-slot) -> (unique (World) u2 at u) (unique (Program io-lvl) next))
    (let-match many fuel (Succ k) ((Zero) (runtime-error out-of-fuel u)))
    (let ((erased _) (many hp3) (erased _) (many vs) (erased pk) (unique (ElabWorld) eu)) (apply 0 0 _ k _ hp1 f0 (Nil _) many-one _ pf $ MkElabWorld _ $ place-at _ u))
    (let-match unique eu (MkElabWorld _ pu))
    (let ((unique u1)) (unplace-at _ _ _ pu))
    (let-match erased (placed-slot _ _ _ pu) (Refl _ _))
    (tail $ interp-program fuel pcs pf _ hp3 (vals-one _ vs pk) u1))
  (values w (Continue _ step)))

; ---- The finals in order, each as lib/program.ml's consume has it; the finals stay at the history they were
; recorded at and each is widened to the current one as it is reached, so the walk is structural.

(def-fns finals-lvl $ (many interp-finals : (many (Env) env) (many (List $ String) pargs) (many (Bool) with-env) (many (Bool) with-exec) (erased (Hist Block) hs0) (subterm many (List $ Pair (Ref Block hs0) $ Term) fi) (erased (Hist Block) hs) (many (Heap hs) hp) (erased (Suffix Block hs hs0) le) (unique (World) w at vacant-slot) -> (unique (World) w2 at w) (unique (Program io-lvl) p))
  (let-match many fi (Cons _ f rest) ((Nil _) (values w (Exit _ exit-ok))))
  (let-match many f (MkPair _ _ v0 ty))
  (let ((many v)) (widen-ref _ _ le v0))
  (let ((unique (Unit) u)) (MkUnit))
  (match many (classify-final env ty) _
    ((FProgram)
      (let ((many pcs)) $ answer-ctors env (Cons _ "Program" $ Cons _ "Stopwatch" $ Cons _ "Unit" $ Cons _ "Maybe" $ Cons _ "Result" $ Cons _ "List" $ Cons _ "Pair" $ Cons _ "EntryKind" $ Cons _ "Change" $ Cons _ "Usage" $ Cons _ "Exited" $ Cons _ "ExecJob" $ Cons _ "ExecResults" $ Cons _ "Request" $ Nil _) $ Nil _)
      (let ((unique w1) (many base)) (world-do _ w (Measure (Stop))))
      (let ((many rq)) $ match many (prelude-adt env "Request") (((List $ Ctor) _)) ((Some _ a) (adt-ctors a)) ((None _) (Nil _)))
      (def-fns perform-lvl $ (many perform : (erased (Hist Block) h) (many (Heap h) hq) (many (Ref Block h) req) (unique (ElabWorld) wo) ->
          (erased (Hist Block) h2) (many (Heap h2) hq2) (erased (Suffix Block h2 h) lq) (many (Ref Block h2) r) (unique (ElabWorld) wo2 at wo))
        (let-match many hq (MkHeap _ _ _ _ crash))
        (let-match many crash (None _)
          ((Some _ m) (let ((erased hl2) (many hq2) (erased sf2) (many e)) $ halloc _ hq $ BError _ m) (values hl2 hq2 sf2 e wo)))
        (let-match unique wo (MkElabWorld _ pw))
        (let ((unique w0)) (unplace-at _ _ _ pw))
        (let-match erased (placed-slot _ _ _ pw) (Refl _ _))
        (let ((erased hl2) (many hq2) (erased sf2) (many r) (unique w3)) $ perform-request pcs rq pargs with-env with-exec base _ hq req w0)
        (values hl2 hq2 sf2 r $ MkElabWorld _ $ place-at _ w3))
      (def-fns perform-lvl $ (many world-prim : (erased (Hist Block) h) (many (Heap h) hq) (many (Sp) prim) (many (List $ Ref Block h) _args) (unique (ElabWorld) wo) ->
          (erased (Hist Block) h2) (many (Heap h2) hq2) (erased (Suffix Block h2 h) lq) (many (List $ Ref Block h2) r) (unique (ElabWorld) wo2 at wo))
        (let ((erased hl2) (many hq2) (erased sf2) (many e)) $ halloc _ hq $ BError _ $ no-macro-world prim)
        (values hl2 hq2 sf2 (Cons _ e $ Nil _) wo))
      (tail $ interp-program (env-fuel env) pcs (MkPerformer (ElabWorld) 0 0 perform world-prim) _ hp v w1))
    ((FPlain)
      (let-match many (final-text _ hp v env ty) (Some _ text) ((None _) (runtime-error too-deep w)))
      (tail $ interp-finals env pargs with-env with-exec _ rest _ hp le $ say-to (BFalse) (str-cat text "\n") w))
    ((FThunk t)
      (let-match many (env-fuel env) (Succ k) ((Zero) (runtime-error out-of-fuel w)))
      (let ((erased _) (many hp1) (erased le1) (many vs) (erased pk) (unique (Unit) _)) (apply 0 0 _ k _ hp v (Nil _) many-one _ (compile-time 0 0) u))
      (let ((many r)) (vals-one _ vs pk))
      (let-match many (heap-crash _ hp1) (None _) ((Some _ m) (runtime-error m w)))
      (let-match many (final-text _ hp1 r env t) (Some _ text) ((None _) (runtime-error too-deep w)))
      (tail $ interp-finals env pargs with-env with-exec _ rest _ hp1 (hist-le-trans _ _ _ le le1) $ say-to (BFalse) (str-cat text "\n") w))
    ((FMain)
      (let ((unique w1) (many input)) (world-do _ w (ReadRemaining)))
      (let-match many (env-fuel env) (Succ k) ((Zero) (runtime-error out-of-fuel w1)))
      (let ((erased _) (many hp1) (erased le1) (many s)) (alloc-ext _ hp (PStr input)))
      (let ((erased _) (many hp2) (erased le2) (many vs) (erased pk) (unique (Unit) _)) (apply 0 0 _ k _ hp1 (widen-ref _ _ le1 v) (Cons _ s (Nil _)) many-one _ (compile-time 0 0) u))
      (let ((erased le12)) (hist-le-trans _ _ _ le1 le2))
      (let ((many r)) (vals-one _ vs pk))
      (let-match many (heap-crash _ hp2) (None _) ((Some _ m) (runtime-error m w1)))
      (tail $ interp-finals env pargs with-env with-exec _ rest _ hp2 (hist-le-trans _ _ _ le le12) $ say-to (BFalse) (heap-str _ hp2 r) w1))))
