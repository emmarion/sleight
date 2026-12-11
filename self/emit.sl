(def-fns _ $ (many top-name : (many (Env) env) (many (Nat) x) -> (many (String) s))
  (str-cat "v" $ str-cat (nat-str x) $ str-cat "_" $ sanitize $ name-of env x))

(let ((many show-fuel)) 100000)

(def-fns _ $ (many quoted : (many (String) s) -> (many (Rope) r))
  (RStr $ lit-string s))

(def-fns _ $ (many nat-rope : (many (Nat) n) -> (many (Rope) r))
  (RStr $ nat-str n))

(def-fns _ $ (many nat-literal : (many (Nat) n) -> (many (Rope) r))
  (match many (nat-lt n 4611686018427387904) _
    ((BTrue) (rcat3 (RStr "(to_any ") (nat-rope n) $ RStr ")"))
    ((BFalse) (rcat3 (RStr "(to_any (Z.of_string \"") (nat-rope n) $ RStr "\"))"))))

(def-fns _ $ (many bracketed : (subterm many (List $ Rope) rs) -> (many (Rope) r))
  (rcat3 (RStr "[") (rjoin rs "; ") $ RStr "]"))

(def-fns _ $ (many quoted-all : (subterm many (List $ String) ss) (many (List $ Rope) acc) -> (many (List $ Rope) r))
  (let-match many ss (Cons _ s rest) ((Nil _) (list-rev _ acc)))
  (tail $ quoted-all rest $ Cons _ (quoted s) acc))

(def-fns _ $ (many commas : (subterm many (List $ Rope) rs) -> (many (Rope) r))
  (rjoin rs ", "))

(def-fns _ $ (many names-of-ids-onto : (subterm many (List $ Nat) ids) (many (Env) env) (many (List $ Rope) acc) -> (many (List $ Rope) r))
  (let-match many ids (Cons _ x rest) ((Nil _) (list-rev _ acc)))
  (tail $ names-of-ids-onto rest env $ Cons _ (RStr $ top-name env x) acc))

(def-fns _ $ (many names-of-ids : (many (List $ Nat) ids) (many (Env) env) -> (many (List $ Rope) r))
  (names-of-ids-onto ids env $ Nil _))

(def-fns _ $ (many field-names-onto : (subterm many (Nat) n) (many (Nat) i) (many (List $ Rope) acc) -> (many (List $ Rope) r))
  (let-match many n (Succ k) ((Zero) (list-rev _ acc)))
  (tail $ field-names-onto k (Succ i) $ Cons _ (RStr $ str-cat "f" $ nat-str i) acc))

(def-fns _ $ (many field-names : (many (Nat) n) (many (Nat) i) -> (many (List $ Rope) r))
  (field-names-onto n i $ Nil _))

(def-fns _ $ (many nat-range : (subterm many (Nat) n) (many (Nat) i) (many (List $ Nat) acc) -> (many (List $ Nat) r))
  (let-match many n (Succ k) ((Zero) (list-rev _ acc)))
  (tail $ nat-range k (Succ i) $ Cons _ i acc))

; A tuple of values as the runtime keeps it: none is unit, one is bare, more an OCaml tuple.
(def-fns _ $ (many tuple-rope : (many (List $ Rope) rs) -> (many (Rope) r))
  (let-match many rs (Cons _ r rest) ((Nil _) (RStr "(to_any ())")))
  (match many rest _
    ((Nil _) r)
    ((Cons _ _ _) (rcat3 (RStr "(to_any (") (commas rs) $ RStr "))"))))

(def-fns _ $ (many obj-tuple : (subterm many (List $ Rope) rs) (many (Rope) acc) -> (many (Rope) r))
  (let-match many rs (Cons _ _ rest)
    ((Nil _) acc))
  (match many rest _ ((Nil _) (rcat acc $ RStr "Obj.t")) ((Cons _ _ _) (tail $ obj-tuple rest $ rcat acc $ RStr "Obj.t * "))))

; Binding the names to a value of that shape.
(def-fns _ $ (many untuple-rope : (many (List $ Rope) names) (many (Rope) e) (many (Rope) body) -> (many (Rope) r))
  (let-match many names (Cons _ x rest) ((Nil _) body))
  (match many rest _
    ((Nil _) (rcat5 (RStr "(let ") x (RStr " = ") (rcat3 e (RStr " in ") body) $ RStr ")"))
    ((Cons _ _ _) (rcat5 (RStr "(let (") (commas names) (rcat5 (RStr ") = (of_any ") e (RStr " : ") (obj-tuple names $ REmpty) $ RStr ") in ") body $ RStr ")"))))

(def-fns _ $ (many params-rope : (many (List $ Rope) ps) -> (many (Rope) r))
  (match many ps _
    ((Nil _) (RStr "()"))
    ((Cons _ _ _) (rcat3 (RStr "(") (rjoin ps " : Obj.t) (") $ RStr " : Obj.t)"))))

(def-fns _ $ (many arrows-tail : (subterm many (List $ Rope) args) (many (Rope) acc) -> (many (Rope) r))
  (match many args _
    ((Nil _) (rcat acc $ RStr "Obj.t"))
    ((Cons _ _ rest) (tail $ arrows-tail rest $ rcat acc $ RStr "Obj.t -> "))))

(def-fns _ $ (many arrows-rope : (many (List $ Rope) args) -> (many (Rope) r))
  (match many args _
    ((Nil _) (RStr "unit -> Obj.t"))
    ((Cons _ _ _) (arrows-tail args $ REmpty))))

(def-fns _ $ (many args-rope : (many (List $ Rope) args) -> (many (Rope) r))
  (match many args _
    ((Nil _) (RStr "()"))
    ((Cons _ _ _) (rjoin args " "))))

; A call of a value whose OCaml name is unknown: the closure coerced to the call's arity.
(def-fns _ $ (many dyn-call : (many (Rope) f) (many (List $ Rope) args) -> (many (Rope) r))
  (rcat5 (RStr "((of_any ") f (rcat3 (RStr " : ") (arrows-rope args) $ RStr ") ") (args-rope args) $ RStr ")"))

(def-fns _ $ (many lambda-rope : (many (List $ Rope) ps) (many (Rope) body) -> (many (Rope) r))
  (rcat5 (RStr "(fun ") (params-rope ps) (RStr " -> ") body $ RStr ")"))

; ---- The declarations a program needs (lib/extract.ml's shape table): the tagged shapes met, numbered by
; first sight, and the phantom-index copies narrowing a shape to a match's live constructors.

(def-adts $ (Narrow : -> Type)
  enum
  (many MkNarrow : (many (List $ Nat) shape) (many (List $ Nat) live) -> (Narrow)))

; ---- Extraction templates (lib/ffi_templates.txt, ASSUMPTIONS 133): an extern type's matches and builds as
; OCaml text with holes, embedded as lib/embed.sl's extern-templates; a type without one is taken apart and
; built through its view as before.

(def-adts $ (Hole : -> Type)
  enum
  (many HScrut : -> (Hole))
  (many HBody : (many (Nat) i) -> (Hole))
  (many HField : (many (Nat) i) (many (Nat) j) -> (Hole))
  (many HArg : (many (Nat) i) -> (Hole))
  (many HTemp : (many (Nat) k) -> (Hole)))

(def-adts $ (Piece : -> Type)
  enum
  (many PLit : (many (String) s) -> (Piece))
  (many PHole : (many (Hole) h) -> (Piece)))

(def-adts $ (Template : -> Type)
  enum
  (many MkTemplate : (many (String) kind) (many (String) type) (many (Nat) index) (many (List $ Piece) pieces) (many (List $ Nat) outcomes) -> (Template)))

(def-fns _ $ (many parse-hole : (many (String) h) -> (many (Maybe $ Hole) r))
  (let-match many h (SCons c rest) ((SNil) (None _)))
  (let-match many (char-eqb c #\s) (BFalse)
    ((BTrue) (match many (str-is-empty rest) _ ((BTrue) (Some _ $ HScrut)) ((BFalse) (None _)))))
  (match many (char-eqb c #\f) _
    ((BTrue)
      (let-match many (split-on rest #\.) (Cons _ i more) ((Nil _) (None _)))
      (let-match many more (Cons _ j none) ((Nil _) (None _)))
      (let-match many none (Nil _) ((Cons _ _ _) (None _)))
      (let-match many (str-nat i) (Some _ ni)
        ((None _) (None _)))
      (match many (str-nat j) _ ((Some _ nj) (Some _ $ HField ni nj)) ((None _) (None _))))
    ((BFalse)
      (let-match many (str-nat rest) (Some _ n) ((None _) (None _)))
      (let-match many (char-eqb c #\b) (BFalse) ((BTrue) (Some _ $ HBody n)))
      (let-match many (char-eqb c #\a) (BFalse)
        ((BTrue) (Some _ $ HArg n)))
      (match many (char-eqb c #\t) _ ((BTrue) (Some _ $ HTemp n)) ((BFalse) (None _))))))

; The pieces of a template's text, accumulated in reverse; a malformed hole stays as text for the OCaml
; compiler to refuse.
(def-fns _ $ (many parse-pieces : (subterm many (Nat) fuel) (many (String) s) (many (List $ Piece) acc) -> (many (List $ Piece) r))
  (let ((many lit) (many after)) (str-until s #\{))
  (let ((many (List $ Piece) acc1)) $ match many (str-is-empty lit) _ ((BTrue) acc) ((BFalse) (Cons _ (PLit lit) acc)))
  (let-match many after (Some _ rest) ((None _) (list-rev _ acc1)))
  (let ((many name) (many after2)) (str-until rest #\}))
  (let ((many (Piece) piece)) $ match many (parse-hole name) _ ((Some _ h) (PHole h)) ((None _) (PLit $ str-cat3 "{" name "}")))
  (let-match many after2 (Some _ rest2) ((None _) (list-rev _ $ Cons _ piece acc1)))
  (match many fuel _
    ((Zero) (list-rev _ $ Cons _ piece acc1))
    ((Succ f) (tail $ parse-pieces f rest2 $ Cons _ piece acc1))))

(def-fns _ $ (many parse-template : (many (String) line) -> (many (Maybe $ Template) r))
  (let ((many head) (many after)) (str-until line #\:))
  (let-match many after (Some _ text) ((None _) (None _)))
  (let ((many n) (erased _)) (str-length text))
  (let ((many pieces)) $ parse-pieces n text $ Nil _)
  (let-match many (split-on head #\space) (Cons _ kind more) ((Nil _) (None _)))
  (let-match many more (Cons _ type rest) ((Nil _) (None _)))
  (let-match many (or (str-eqb kind "match") $ str-eqb kind "fn") (BFalse) ((BTrue) (Some _ $ MkTemplate kind type 0 pieces $ Nil _)))
  (let-match many rest (Cons _ i _) ((Nil _) (None _)))
  (let-match many (str-nat i) (Some _ n2)
    ((None _) (None _)))
  (match many (str-eqb kind "build") _ ((BTrue) (Some _ $ MkTemplate kind type n2 pieces $ Nil _)) ((BFalse) (None _))))

(def-fns _ $ (many parse-templates : (subterm many (List $ String) lines) (many (List $ Template) acc) -> (many (List $ Template) r))
  (let-match many lines (Cons _ line rest) ((Nil _) (list-rev _ acc)))
  (tail $ parse-templates rest $ match many (parse-template line) (((List $ Template) _)) ((Some _ t) (Cons _ t acc)) ((None _) acc)))

(def-fns _ $ (many find-entry : (subterm many (List $ Template) ts) (many (String) kind) (many (String) type) (many (Nat) index) -> (many (Maybe $ Template) r))
  (let-match many ts (Cons _ t rest) ((Nil _) (None _)))
  (let-match many t (MkTemplate b ty i _ _))
  (let ((many hit)) $ match many (nat-eqb i index) (((Bool) _)) ((BFalse) (BFalse)) ((BTrue) (and (str-eqb b kind) $ str-eqb ty type)))
  (match many hit _
    ((BTrue) (Some _ t))
    ((BFalse) (tail $ find-entry rest kind type index))))

(def-fns _ $ (many find-template : (many (List $ Template) ts) (many (String) kind) (many (String) type) (many (Nat) index) -> (many (Maybe $ List $ Piece) r))
  (let-match many (find-entry ts kind type index) (Some _ t) ((None _) (None _)))
  (let-match many t (MkTemplate _ _ _ ps _))
  (Some _ ps))

(def-fns _ $ (many str-is-name : (subterm many (String) s) -> (many (Bool) r))
  (match many s _
    ((SNil) (BTrue))
    ((SCons c rest) (and (or (char-eqb c #\_) $ or (char-eqb c #\') $ or (char-between c #\0 #\9) $ or (char-between c #\a #\z) $ char-between c #\A #\Z) $ tail $ str-is-name rest))))

(def-fns _ $ (many rope-is-name : (many (Rope) r) -> (many (Bool) b))
  (let ((many s)) $ rope-str r)
  (and (not $ str-is-empty s) $ str-is-name s))

(def-adts $ (Decls : -> Type)
  enum
  (many MkDecls : (many (List $ List $ Nat) shape-list) (many (List $ Narrow) narrows) (many (List $ Template) templates) (many (List $ Nat) consts) -> (Decls)))

(def-fns _ $ (many decl-templates : (many (Decls) d) -> (many (List $ Template) ts))
  (match many d _ ((MkDecls _ _ ts _) ts)))

(def-fns _ $ (many decl-const : (many (Decls) d) (many (Nat) id) -> (many (Decls) r))
  (match many d _ ((MkDecls shapes2 narrows ts cs) (MkDecls shapes2 narrows ts $ Cons _ id cs))))

(def-fns _ $ (many decl-take-consts : (many (Decls) d) -> (many (Decls) r) (many (List $ Nat) cs))
  (match many d _ ((MkDecls shapes2 narrows ts cs) (values (MkDecls shapes2 narrows ts $ Nil _) cs))))

(def-fns _ $ (many decl-shape-index : (subterm many (List $ List $ Nat) ss) (many (List $ Nat) s) (many (Nat) i) -> (many (Maybe $ Nat) r))
  (let-match many ss (Cons _ x rest)
    ((Nil _) (None _)))
  (match many (nat-list-eq x s) _ ((BTrue) (Some _ i)) ((BFalse) (tail $ decl-shape-index rest s $ Succ i))))

(def-fns _ $ (many narrow-index : (subterm many (List $ Narrow) ns) (many (List $ Nat) s) (many (List $ Nat) live) (many (Nat) i) -> (many (Maybe $ Nat) r))
  (let-match many ns (Cons _ n rest) ((Nil _) (None _)))
  (let-match many n (MkNarrow s2 live2))
  (let ((many hit)) $ match many (nat-list-eq s2 s) (((Bool) _)) ((BTrue) (nat-list-eq live2 live)) ((BFalse) (BFalse)))
  (match many hit _ ((BTrue) (Some _ i)) ((BFalse) (tail $ narrow-index rest s live $ Succ i))))

(def-fns _ $ (many index-str : (many (Maybe $ Nat) i) -> (many (String) s))
  (match many i _ ((Some _ n) (nat-str n)) ((None _) "missing")))

(def-fns _ $ (many shape-name : (many (Decls) d) (many (List $ Nat) s) -> (many (String) r))
  (match many d _ ((MkDecls shapes2 _ _ _) (str-cat "t" $ index-str $ decl-shape-index shapes2 s 0))))

(def-fns _ $ (many ctor-name-at : (many (Decls) d) (many (List $ Nat) s) (many (Nat) i) -> (many (String) r))
  (match many d _ ((MkDecls shapes2 _ _ _) (str-cat3 "K" (index-str $ decl-shape-index shapes2 s 0) $ str-cat "_" $ nat-str i))))

(def-fns _ $ (many wide-name : (many (Decls) d) (many (List $ Nat) s) -> (many (String) r))
  (match many d _ ((MkDecls shapes2 _ _ _) (str-cat3 "K" (index-str $ decl-shape-index shapes2 s 0) "_w"))))

(def-fns _ $ (many narrow-name : (many (Decls) d) (many (List $ Nat) s) (many (List $ Nat) live) -> (many (String) r))
  (match many d _ ((MkDecls _ narrows _ _) (str-cat3 (shape-name d s) "_n" $ index-str $ narrow-index narrows s live 0))))

(def-fns _ $ (many add-shape : (many (List $ List $ Nat) ss) (many (List $ Nat) s) -> (many (List $ List $ Nat) r))
  (let-match many (decl-shape-index ss s 0) (None _)
    ((Some _ _) ss))
  (let ((many r) (erased _)) $ list-append _ ss $ Cons _ s $ Nil _)
  r)

(def-fns _ $ (many decl-shape : (many (Decls) d) (many (List $ Nat) s) -> (many (Decls) r))
  (match many d _ ((MkDecls shapes2 narrows ts cs) (MkDecls (add-shape shapes2 s) narrows ts cs))))

(def-fns _ $ (many decl-call-template : (many (Decls) d) (many (Nat) id) (many (List $ Piece) ps) (many (List $ Nat) outcomes) -> (many (Decls) r))
  (let-match many d (MkDecls shapes2 narrows ts cs))
  (let ((many d2)) $ MkDecls shapes2 narrows (Cons _ (MkTemplate "call" "" id ps outcomes) ts) cs)
  (match many outcomes _ ((Nil _) d2) (else (decl-shape d2 outcomes))))

(def-fns _ $ (many decl-narrow : (many (Decls) d) (many (List $ Nat) s) (many (List $ Nat) live) -> (many (Decls) r))
  (let-match many d (MkDecls shapes2 narrows ts cs))
  (let-match many (narrow-index narrows s live 0) (None _) ((Some _ _) d))
  (let ((many r) (erased _)) $ list-append _ narrows $ Cons _ (MkNarrow s live) $ Nil _)
  (MkDecls (add-shape shapes2 s) r ts cs))

(def-fns _ $ (many nat-insert : (many (Nat) x) (subterm many (List $ Nat) xs) (many (List $ Nat) acc) -> (many (List $ Nat) r))
  (let-match many xs (Cons _ y rest) ((Nil _) (list-rev-onto _ acc $ Cons _ x $ Nil _)))
  (match many (nat-cmp x y) _
    ((CLt _ _ _ _ _) (list-rev-onto _ acc $ Cons _ x xs))
    ((CEq _ _ _) (list-rev-onto _ acc xs))
    ((CGt _ _ _ _ _) (tail $ nat-insert x rest $ Cons _ y acc))))

(def-fns _ $ (many live-key-onto : (subterm many (List $ Nat) live) (many (List $ Nat) acc) -> (many (List $ Nat) r))
  (let-match many live (Cons _ x rest) ((Nil _) acc))
  (tail $ live-key-onto rest $ nat-insert x acc $ Nil _))

; The key of a narrowing: the live discriminants sorted, each once.
(def-fns _ $ (many live-key : (many (List $ Nat) live) -> (many (List $ Nat) r))
  (live-key-onto live $ Nil _))

(def-fns _ $ (many adt-shape : (many (Adt) adt) -> (many (List $ Nat) r))
  (ctor-arities $ adt-ctors adt))

(def-fns _ $ (many filled-count : (subterm many (List $ Nat) s) (many (Nat) k) -> (many (Nat) n))
  (let-match many s (Cons _ a rest) ((Nil _) k))
  (tail $ filled-count rest $ match many a (((Nat) _)) ((Zero) k) ((Succ _) (Succ k))))

(def-fns _ $ (many shape-wide : (many (List $ Nat) s) -> (many (Bool) r))
  (nat-lt 244 $ filled-count s 0))

(def-fns _ $ (many widest : (subterm many (List $ Nat) s) (many (Nat) m) -> (many (Nat) n))
  (let-match many s (Cons _ a rest) ((Nil _) m))
  (tail $ widest rest $ match many (nat-lt a m) (((Nat) _)) ((BTrue) m) ((BFalse) a)))

; Whether the live set leaves a constructor out, so the match is on a narrowed copy of the shape.
(def-fns _ $ (many narrowed : (many (Adt) adt) (many (List $ Nat) live) -> (many (Bool) r))
  (and (nat-lt (list-length _ $ live-key live) $ list-length _ $ adt-ctors adt) $ not $ shape-wide $ adt-shape adt))

; ---- Constructing, taking apart, and the runtime forms of constructors and Matchables


(def-fns _ $ (many record-fields : (subterm many (List $ Rope) fs) (many (Nat) i) (many (List $ Rope) acc) -> (many (List $ Rope) r))
  (let-match many fs (Cons _ f rest) ((Nil _) (list-rev _ acc)))
  (tail $ record-fields rest (Succ i) $ Cons _ (rcat3 (RStr $ str-cat3 "f" (nat-str i) " = ") f $ REmpty) acc))

(def-fns _ $ (many record-types : (subterm many (Nat) count) (many (Nat) i) (many (List $ Rope) acc) -> (many (List $ Rope) r))
  (let-match many count (Succ k) ((Zero) (list-rev _ acc)))
  (tail $ record-types k (Succ i) $ Cons _ (RStr $ str-cat3 "mutable f" (nat-str i) " : Obj.t") acc))

(def-fns _ $ (many padded : (subterm many (Nat) n) (many (List $ Rope) fs) (many (String) fill) (many (List $ Rope) acc) -> (many (List $ Rope) r))
  (let-match many n (Succ k) ((Zero) (list-rev _ acc)))
  (match many fs _
    ((Nil _) (tail $ padded k (Nil _) fill $ Cons _ (RStr fill) acc))
    ((Cons _ f rest) (tail $ padded k rest fill $ Cons _ f acc))))

(def-fns _ $ (many pattern-rope : (many (Decls) d) (many (List $ Nat) s) (many (Nat) i) (many (List $ Rope) fs) (many (String) fill) -> (many (Rope) r))
  (let-match many fs (Cons _ _ _) ((Nil _) (RStr $ ctor-name-at d s i)))
  (let ((many head) (many all)) $ match many (shape-wide s) (((String) _) ((List $ Rope) _))
    ((BTrue) (values (str-cat3 (wide-name d s) " { d = " $ str-cat (nat-str i) "; ") (padded (widest s 0) fs fill $ Nil _)))
    ((BFalse) (values (str-cat (ctor-name-at d s i) " { ") fs)))
  (rcat3 (RStr head) (rjoin (record-fields all 0 $ Nil _) "; ") $ RStr " }"))

(def-adts $ (Arm : -> Type)
  enum
  (many MkArm : (many (Nat) d) (many (List $ Rope) fs) (many (Rope) body) -> (Arm)))

; A template filled: the scrutinee's name, the prefix of this instantiation's temporaries (the nesting
; depth, distinct along any path since a body sits in tail position and every other hole is a name), the
; arms and live set, the default's text, and the build arguments' names.
(def-adts $ (Filling : -> Type)
  enum
  (many MkFilling : (many (String) scrut) (many (String) prefix) (many (List $ Arm) arms) (many (List $ Nat) live) (many (Rope) dflt) (many (List $ Rope) args) -> (Filling)))

(def-fns _ $ (many arm-at : (subterm many (List $ Arm) arms) (many (Nat) i) -> (many (Maybe $ Arm) r))
  (let-match many arms (Cons _ arm rest)
    ((Nil _) (None _)))
  (let-match many arm (MkArm d _ _))
  (match many (nat-eqb d i) _ ((BTrue) (Some _ arm)) ((BFalse) (tail $ arm-at rest i))))

(def-fns _ $ (many fill-hole : (many (Filling) f) (many (Hole) h) -> (many (Rope) r))
  (let-match many f (MkFilling scrut prefix arms live dflt args))
  (match many h _
    ((HScrut) (RStr scrut))
    ((HTemp k) (RStr $ str-cat3 prefix "_t" $ nat-str k))
    ((HArg i) (list-nth-or _ args i $ RStr "(absurd ())"))
    ((HBody i)
      (match many (arm-at arms i) _
        ((Some _ arm) (match many arm _ ((MkArm _ _ body) body)))
        ((None _) (match many (list-mem-bin live i) _ ((BTrue) dflt) ((BFalse) (RStr "(absurd ())"))))))
    ((HField i j)
      (let-match many (arm-at arms i) (Some _ arm)
        ((None _) (RStr $ str-cat3 prefix "_f" $ str-cat3 (nat-str i) "_" $ nat-str j)))
      (match many arm _ ((MkArm _ fs _) (list-nth-or _ fs j $ RStr "_"))))))

(def-fns _ $ (many fill-pieces : (subterm many (List $ Piece) ps) (many (Filling) f) (many (Rope) acc) -> (many (Rope) r))
  (let-match many ps (Cons _ p rest) ((Nil _) acc))
  (tail $ fill-pieces rest f $ rcat acc $ match many p (((Rope) _)) ((PLit s) (RStr s)) ((PHole h) (fill-hole f h))))

; Each build argument as the name the template reads: its own when it is one, else a temporary bound to it.
(def-fns _ $ (many bind-args-onto : (many (String) prefix) (subterm many (List $ Rope) args) (many (Nat) i) (many (List $ Rope) names) (many (List $ Rope) binds) -> (many (List $ Rope) names2) (many (List $ Rope) binds2))
  (let-match many args (Cons _ arg rest) ((Nil _) (values (list-rev _ names) (list-rev _ binds))))
  (let-match many (rope-is-name arg) (BFalse) ((BTrue) (tail $ bind-args-onto prefix rest (Succ i) (Cons _ arg names) binds)))
  (let ((many x)) $ str-cat3 prefix "_a" $ nat-str i)
  (tail $ bind-args-onto prefix rest (Succ i) (Cons _ (RStr x) names) $ Cons _ (rcat (RStr $ str-cat x " = ") arg) binds))

(def-fns _ $ (many bind-args : (many (String) prefix) (many (List $ Rope) args) (many (Nat) i) -> (many (List $ Rope) names) (many (List $ Rope) binds))
  (bind-args-onto prefix args i (Nil _) (Nil _)))

(def-fns _ $ (many let-binds-rope : (many (List $ Rope) binds) (many (Rope) body) -> (many (Rope) r))
  (match many binds _
    ((Nil _) body)
    ((Cons _ _ _) (rcat5 (RStr "(let ") (rjoin binds " in let ") (RStr " in ") body $ RStr ")"))))

; A tuple of values with each entry that is not a name bound first: ocamlopt (4.14.1 here; the issue
; reports 5.x too) fails with `Selection.size_expr` when a call it inlines puts an unused one-field block
; inside a tuple's field, https://github.com/ocaml/ocaml/issues/15154.
(def-fns _ $ (many values-rope : (many (Nat) depth) (many (List $ Rope) rs) -> (many (Rope) r))
  (let-match many rs (Cons _ r rest) ((Nil _) (tuple-rope rs)))
  (let-match many rest (Cons _ _ _) ((Nil _) r))
  (let ((many names) (many binds)) $ bind-args (str-cat "tup" $ nat-str depth) rs 0)
  (let-binds-rope binds $ tuple-rope names))

(def-fns _ $ (many has-outcomes : (subterm many (List $ Piece) ps) -> (many (Bool) r))
  (let-match many ps (Cons _ p rest) ((Nil _) (BFalse)))
  (let-match many p (PHole h) ((PLit _) (tail $ has-outcomes rest)))
  (match many h _ ((HBody _) (BTrue)) (else (tail $ has-outcomes rest))))

(def-fns _ $ (many dummy-fields : (many (String) prefix) (many (Nat) i) (subterm many (Nat) n) (many (Nat) j) (many (List $ Rope) acc) -> (many (List $ Rope) r))
  (let-match many n (Succ k) ((Zero) (list-rev _ acc)))
  (tail $ dummy-fields prefix i k (Succ j) $ Cons _ (RStr $ str-cat3 prefix "_f" $ str-cat3 (nat-str i) "_" $ nat-str j) acc))

(def-fns _ $ (many tagged-build : (many (Decls) d) (many (List $ Nat) s) (many (Nat) i) (many (List $ Rope) fs) -> (many (Rope) r))
  (rcat3 (RStr "(to_any (") (pattern-rope d s i fs "(to_any ())") $ RStr "))"))

(def-fns _ $ (many outcome-builds : (many (Decls) d) (many (List $ Nat) s) (subterm many (List $ Nat) rest) (many (Nat) i) (many (String) prefix) (many (List $ Arm) acc) -> (many (List $ Arm) r))
  (let-match many rest (Cons _ n more) ((Nil _) (list-rev _ acc)))
  (let ((many fs)) $ dummy-fields prefix i n 0 $ Nil _)
  (tail $ outcome-builds d s more (Succ i) prefix $ Cons _ (MkArm i fs $ tagged-build d s i fs) acc))

(def-fns _ $ (many templated-fill : (many (List $ Piece) ps) (many (String) prefix) (many (List $ Rope) args) (many (List $ Arm) arms) (many (Rope) open) (many (Rope) close) -> (many (Rope) r))
  (let ((many names) (many binds)) (bind-args prefix args 0))
  (let ((many text)) $ fill-pieces ps (MkFilling "" prefix arms (Nil _) (REmpty) names) $ REmpty)
  (let-binds-rope binds $ rcat5 open (RStr "(") text (RStr ")") close))

(def-fns _ $ (many templated-build : (many (Decls) d) (many (List $ Piece) ps) (many (List $ Nat) outcomes) (many (Nat) depth) (many (List $ Rope) args) -> (many (Rope) r))
  (let ((many prefix)) $ str-cat "x" $ nat-str depth)
  (templated-fill ps prefix args (outcome-builds d outcomes outcomes 0 prefix $ Nil _) (REmpty) (REmpty)))

; How many of the constructors from i on the default stands for: those live with no arm of their own.
(def-fns _ $ (many count-defaulted : (subterm many (Nat) n) (many (Nat) i) (many (List $ Arm) arms) (many (List $ Nat) live) (many (Nat) acc) -> (many (Nat) r))
  (let-match many n (Succ k) ((Zero) acc))
  (tail $ count-defaulted k (Succ i) arms live $ match many (and (list-mem-bin live i) $ match many (arm-at arms i) (((Bool) _)) ((None _) (BTrue)) ((Some _ _) (BFalse))) (((Nat) _))
    ((BTrue) (Succ acc))
    ((BFalse) acc)))

(def-fns _ $ (many fused-arms-push : (many (Decls) d) (many (List $ Nat) s) (many (Nat) n) (many (Nat) i) (many (String) prefix) (many (Rope) x) (many (List $ Arm) arms) (many (List $ Nat) live) (many (Maybe $ Rope) dflt) (many (Bool) shared) (many (List $ Arm) later) -> (many (List $ Arm) r))
  (let-match many (arm-at arms i) (None _)
    ((Some _ arm) (match many arm _ ((MkArm _ fs body) (Cons _ (MkArm i fs $ untuple-rope (Cons _ x $ Nil _) (tagged-build d s i fs) body) later)))))
  (let-match many dflt (Some _ dd) ((None _) later))
  (let-match many (list-mem-bin live i) (BTrue) ((BFalse) later))
  (let ((many fs)) $ dummy-fields prefix i n 0 $ Nil _)
  (let ((many v)) $ tagged-build d s i fs)
  (Cons _ (MkArm i fs $ match many shared (((Rope) _)) ((BTrue) (rcat3 (RStr $ str-cat3 "(" prefix "_d ") v $ RStr ")")) ((BFalse) (untuple-rope (Cons _ x $ Nil _) v dd))) later))

(def-fns _ $ (many fused-arms : (many (Decls) d) (many (List $ Nat) s) (subterm many (List $ Nat) rest) (many (Nat) i) (many (String) prefix) (many (Rope) x) (many (List $ Arm) arms) (many (List $ Nat) live) (many (Maybe $ Rope) dflt) (many (Bool) shared) (many (List $ Arm) acc) -> (many (List $ Arm) r))
  (let-match many rest (Cons _ n more) ((Nil _) (list-rev _ acc)))
  (tail $ fused-arms d s more (Succ i) prefix x arms live dflt shared $ fused-arms-push d s n i prefix x arms live dflt shared acc))

(def-fns _ $ (many templated-fused : (many (Decls) d) (many (List $ Piece) ps) (many (Nat) depth) (many (List $ Rope) args) (many (List $ Nat) s) (many (List $ Nat) live) (many (Rope) x) (many (List $ Arm) arms) (many (Maybe $ Rope) dflt) -> (many (Rope) r))
  (let ((many prefix)) $ str-cat "x" $ nat-str depth)
  (let ((many shared)) $ nat-lt 1 $ count-defaulted (list-length _ s) 0 arms live 0)
  (let ((many (Rope) open) (many (Rope) close))
    (match many dflt _
      ((Some _ dd) (match many shared _ ((BTrue) (values (rcat5 (RStr $ str-cat3 "(let " prefix "_d ") x (RStr " = ") dd $ RStr " in ") (RStr ")"))) ((BFalse) (values (REmpty) (REmpty)))))
      ((None _) (values (REmpty) (REmpty)))))
  (templated-fill ps prefix args (fused-arms d s s 0 prefix x arms live dflt shared $ Nil _) open close))

; A match through its template: the scrutinee bound to a name unless it is one, a default filling more
; than one arm bound once as a thunk so its text is written once, and each arm's body in place.
(def-fns _ $ (many templated-dispatch : (many (List $ Piece) ps) (many (Nat) depth) (many (Nat) ctors) (many (List $ Nat) live) (many (Rope) scrut0) (many (List $ Arm) arms) (many (Maybe $ Rope) dflt) -> (many (Rope) r))
  (let ((many prefix)) $ str-cat "x" $ nat-str depth)
  (let ((many (Rope) dr) (many (Rope) open) (many (Rope) close))
    (match many dflt _
      ((None _) (values (RStr "(absurd ())") (REmpty) (REmpty)))
      ((Some _ d)
        (match many (nat-lt 1 $ count-defaulted ctors 0 arms live 0) _
          ((BTrue) (values (RStr $ str-cat3 "(" prefix "_d ())") (rcat3 (RStr $ str-cat3 "(let " prefix "_d () = ") d $ RStr " in ") (RStr ")")))
          ((BFalse) (values d (REmpty) (REmpty)))))))
  (let ((many (String) name) (many (Rope) let-open) (many (Rope) let-close))
    (match many (rope-is-name scrut0) _
      ((BTrue) (values (rope-str scrut0) (REmpty) (REmpty)))
      ((BFalse) (values prefix (rcat3 (RStr $ str-cat3 "(let " prefix " = ") scrut0 $ RStr " in ") (RStr ")")))))
  (let ((many text)) $ fill-pieces ps (MkFilling name prefix arms live dr $ Nil _) $ REmpty)
  (rcat5 let-open open (rcat3 (RStr "(") text $ RStr ")") close let-close))

(def-fns _ $ (many block-build : (many (Decls) d) (many (List $ Rope) fields) -> (many (Rope) r))
  (rcat3 (RStr "(to_any (") (pattern-rope d (Cons _ (list-length _ fields) $ Nil _) 0 fields "_") $ RStr "))"))

(def-fns _ $ (many plain-build : (many (Decls) d) (many (Ctor) c) (many (List $ Rope) args) -> (many (Rope) r))
  (let-match many (ctor-newtype c) (BFalse) ((BTrue) (tuple-rope args)))
  (match many (ctor-tagged c) _
    ((BTrue) (tagged-build d (ctor-shape c) (ctor-index c) args))
    ((BFalse) (block-build d args))))

(def-fns _ $ (many build-rope : (many (Decls) d) (many (Nat) depth) (many (Ctor) c) (many (List $ Rope) args) -> (many (Rope) r))
  (let-match many c (MkCtor _ _ index _ _ ext shape _))
  (let-match many ext (Some _ e)
    ((None _)
      (plain-build d c args)))
  (match many (find-template (decl-templates d) "build" (ext-type-name e) index) _
    ((Some _ ps) (templated-build d ps (Nil _) depth args))
    ((None _) (rcat3 (RStr $ str-cat3 "(con_" (ext-type-name e) " (to_any (") (pattern-rope d shape index args "_") $ RStr ")))"))))

(def-fns _ $ (many ctor-fn-rope : (many (Decls) d) (many (Ctor) c) -> (many (Rope) r))
  (let ((many fs)) $ field-names (ctor-arity c) 0)
  (rcat5 (RStr "(to_any (fun ") (params-rope fs) (RStr " -> ") (build-rope d 0 c fs) $ RStr "))"))

(def-fns _ $ (many tagged-arms : (many (Decls) d) (many (List $ Nat) s) (subterm many (List $ Arm) arms) (many (Rope) acc) -> (many (Rope) r))
  (let-match many arms (Cons _ arm rest)
    ((Nil _) acc))
  (let-match many arm (MkArm i fs body))
  (tail $ tagged-arms d s rest $ rcat acc $ rcat5 (RStr "| ") (pattern-rope d s i fs "_") (RStr " -> ") body $ RStr " "))

(def-fns _ $ (many default-rope : (many (Maybe $ Rope) dflt) -> (many (Rope) r))
  (match many dflt _ ((Some _ d) d) ((None _) (RStr "(absurd ())"))))

; A match over an ADT's constructors (lib/extract.ml's dispatch): an extern value unwrapped one level first;
; a direct match for a tagged type, on the copy narrowed to the live constructors when some are refuted, so
; that OCaml tests nothing for them; the fields as they stand for an untagged one.
(def-fns _ $ (many block-dispatch : (many (Decls) d) (many (Rope) scrut) (many (List $ Arm) arms) (many (Maybe $ Rope) dflt) -> (many (Rope) r))
  (let-match many arms (Cons _ arm _) ((Nil _) (default-rope dflt)))
  (let-match many arm (MkArm _ fs body))
  (let ((many shape)) $ Cons _ (list-length _ fs) $ Nil _)
  (rcat5 (RStr "(match (of_any ") scrut (RStr $ str-cat3 " : " (shape-name d shape) ") with ")
    (rcat3 (pattern-rope d shape 0 fs "_") (RStr " -> ") body) $ RStr ")"))

(def-fns _ $ (many dispatch-rope : (many (Decls) d) (many (Nat) depth) (many (Adt) adt) (many (List $ Nat) live) (many (Rope) scrut0) (many (List $ Arm) arms) (many (Maybe $ Rope) dflt) -> (many (Rope) r))
  (let-match many (match many (adt-ext adt) (((Maybe $ List $ Piece) _)) ((None _) (None _)) ((Some _ e) (find-template (decl-templates d) "match" (ext-type-name e) 0))) (None _)
    ((Some _ ps) (templated-dispatch ps depth (list-length _ $ adt-ctors adt) live scrut0 arms dflt)))
  (let ((many scrut)) $ match many (adt-ext adt) (((Rope) _)) ((None _) scrut0) ((Some _ e) (rcat3 (RStr $ str-cat3 "(des_" (ext-type-name e) " ") scrut0 $ RStr ")")))
  (match many (and (adt-tagged adt) $ not $ adt-newtype adt) _
    ((BTrue)
      (let ((many shape)) $ adt-shape adt)
      (let ((many ty)) $ match many (narrowed adt live) (((String) _)) ((BTrue) (str-cat "yes " $ narrow-name d shape $ live-key live)) ((BFalse) (shape-name d shape)))
      (let ((many dflt2)) $ match many (shape-wide shape) (((Maybe $ Rope) _)) ((BTrue) (Some _ $ default-rope dflt)) ((BFalse) dflt))
      (let ((many inner))
        (match many arms (((Rope) _))
          ((Nil _) (match many dflt2 (((Rope) _)) ((None _) (RStr "| _ -> .")) ((Some _ dr) (rcat (RStr "| _ -> ") dr))))
          ((Cons _ _ _) (rcat (tagged-arms d shape arms $ REmpty) $ match many dflt2 (((Rope) _)) ((None _) (REmpty)) ((Some _ dr) (rcat (RStr "| _ -> ") dr))))))
      (rcat5 (RStr "(match (of_any ") scrut (RStr $ str-cat3 " : " ty ") with ") inner $ RStr ")"))
    ((BFalse)
      (let-match many (adt-newtype adt) (BTrue)
        ((BFalse) (block-dispatch d scrut arms dflt)))
      (let-match many arms (Cons _ arm _) ((Nil _) (default-rope dflt)))
      (match many arm _ ((MkArm _ fs body) (untuple-rope fs scrut body))))))

; What an arm over a whole ADT does with a constructor's fields: wraps them in Some for one constructor and
; None for the rest, takes the first, or makes the driver's request of them.
(def-adts $ (ArmKind : -> Type)
  enum
  (many AkOption : (many (String) cname) -> (ArmKind))
  (many AkField : -> (ArmKind))
  (many AkVariant : -> (ArmKind))
  (many AkTuple : -> (ArmKind))
  (many AkIs : (many (String) cname) -> (ArmKind))
  (many AkIndex : -> (ArmKind)))

(def-fns _ $ (many bool-ml : (many (Bool) b) -> (many (String) s))
  (match many b _ ((BTrue) "true") ((BFalse) "false")))

(def-fns _ $ (many arm-body : (many (ArmKind) k) (many (Ctor) c) (many (List $ Rope) fs) -> (many (Rope) r))
  (let-match many k (AkOption cname)
    ((AkField) (match many fs _ ((Nil _) (RStr "(absurd ())")) ((Cons _ f _) f)))
    ((AkVariant) (match many fs _
      ((Nil _) (RStr $ str-cat3 "(Driver_core." (ctor-name c) ")"))
      (else (rcat3 (RStr $ str-cat3 "(Driver_core." (ctor-name c) " (") (commas fs) $ RStr "))"))))
    ((AkTuple) (rcat3 (RStr "(") (commas fs) $ RStr ")"))
    ((AkIs n) (RStr $ bool-ml $ str-eqb n $ ctor-name c))
    ((AkIndex) (RStr $ str-cat "print_int " $ nat-str $ ctor-index c)))
  (match many (str-cmp (ctor-name c) cname) _
    ((CEq _ _ _) (rcat3 (RStr "(Some (") (commas fs) $ RStr "))"))
    (else (RStr "None"))))

(def-fns _ $ (many ctor-arms : (many (Decls) d) (subterm many (List $ Ctor) cs) (many (ArmKind) k) (many (List $ Arm) acc) -> (many (List $ Arm) r))
  (let-match many cs (Cons _ c rest) ((Nil _) (list-rev _ acc)))
  (let ((many fs)) $ field-names (ctor-arity c) 0)
  (tail $ ctor-arms d rest k $ Cons _ (MkArm (ctor-index c) fs $ arm-body k c fs) acc))

(def-fns _ $ (many all-live : (many (Adt) adt) -> (many (List $ Nat) r))
  (nat-range (list-length _ $ adt-ctors adt) 0 $ Nil _))

; A Matchable at runtime: the identity for a plain type, for an extern type the FFI's unwrap into the shape
; its constructors describe, which a held match then matches on directly.
(def-fns _ $ (many held-arms : (subterm many (List $ Ctor) cs) (many (Decls) d) (many (List $ Arm) acc) -> (many (List $ Arm) r))
  (let-match many cs (Cons _ c rest) ((Nil _) (list-rev _ acc)))
  (let ((many fs)) $ field-names (ctor-arity c) 0)
  (tail $ held-arms rest d $ Cons _ (MkArm (ctor-index c) fs $ plain-build d c fs) acc))

(def-fns _ $ (many matchable-rope : (many (Adt) adt) (many (Decls) d) -> (many (Rope) r))
  (match many (adt-ext adt) _
    ((None _) (RStr "m_plain"))
    ((Some _ _) (rcat3 (RStr "(to_any (fun held -> ") (dispatch-rope d 0 adt (all-live adt) (RStr "held") (held-arms (adt-ctors adt) d $ Nil _) $ None _) $ RStr "))"))))

(def-fns _ $ (many z-rope : (many (Nat) n) -> (many (Rope) r))
  (rcat3 (RStr "(Z.of_string \"") (nat-rope n) $ RStr "\")"))

(def-fns _ $ (many spot-rope : (many (String) file) (many (Spot) p) -> (many (Rope) r))
  (let-match many (spot-pos file p) (MkPos f l c) ((NoPos) (RStr "Ffi_core.NoLoc")))
  (rcat3 (rcat3 (RStr "(Ffi_core.At { file = ") (quoted f) $ RStr "; line = ") (rcat3 (z-rope l) (RStr "; col = ") (z-rope c)) $ RStr " })"))

; ---- The head of a call: a constructor the elaborator saw, a function with an OCaml name, or a value.

(def-adts $ (Head : -> Type)
  enum
  (many HCtor : (many (Ctor) c) -> (Head))
  (many HFn : (many (String) name) (many (Nat) id) -> (Head))
  (many HDyn : -> (Head)))

; ---- Names for the frames code binds: one per id, in step with the frames (ASSUMPTIONS 127); a function
; bound by a group is named, so a call of it is direct, a value use its closure.

(def-adts $ (Named : -> Type)
  enum
  (many NmVal : (many (Rope) r) -> (Named))
  (many NmFn : (many (String) name) (many (Nat) id) -> (Named))
  (many NmKnown : (many (Rope) r) (many (Head) h) -> (Named))
  (many NmConst : (many (Nat) id) -> (Named)))

(def-adts $ (Names : ((List $ List $ Nat) ctx) -> Type)
  enum
  (many NmNil : -> (Names (Nil (List (Nat)))))
  (many NmFrame : (erased (List $ List $ Nat) ctx) (many (List $ Nat) f) (many (List $ Named) rs) (erased (Lockstep (Nat) (Named) f rs) lk) (many (Names ctx) rest) -> (Names (Cons (List (Nat)) f ctx))))

(def-fns _ $ (many names-depth-onto : (erased (List $ List $ Nat) ctx) (subterm many (Names ctx) ns) (many (Nat) n) -> (many (Nat) r))
  (match many ns _
    ((NmNil) n)
    ((NmFrame _ _ _ _ rest) (tail $ names-depth-onto _ rest $ Succ n))))

(def-fns _ $ (many names-depth : (erased (List $ List $ Nat) ctx) (many (Names ctx) ns) -> (many (Nat) n))
  (names-depth-onto _ ns 0))

(def-fns _ $ (many names-get : (erased (Nat) x) (erased (List $ List $ Nat) ctx) (subterm many (Mem x ctx) p) (many (Names ctx) ns) -> (many (Named) r))
  (match many p _
    ((MHere _ _ _ q)
      (let-match many ns (NmFrame _ _ rs lk _))
      (let ((many r) (erased _)) $ at-get _ _ _ q rs lk) r)
    ((MThere _ _ _ q)
      (let-match many ns (NmFrame _ _ _ _ rest))
      (tail $ names-get _ _ q rest))))

(def-fns _ $ (many target-named : (erased (List $ List $ Nat) ctx) (many (Code ctx many-one) c) (many (Names ctx) ns) -> (many (Named) r))
  (match many c _
    ((CVar _ _ p) (names-get _ _ p ns))
    ((CConst _ t) (NmConst t))
    (else (NmVal $ RStr "(failwith \"internal: an alias with no target\")"))))

(def-fns _ $ (many alias-named : (erased (List $ List $ Nat) ctx) (erased (List $ Nat) all) (many (Names (Cons (List (Nat)) all ctx)) whole) (erased (List $ Nat) f st f2)
    (subterm many (List $ Named) rs) (erased (Lockstep (Nat) (Named) f2 rs) lk) (erased (LRevOnto (Nat) st f2 f) p) (many (List $ Pair (Nat) $ Func all ctx) fns)
    (many (List $ Named) acc) (erased (Lockstep (Nat) (Named) st acc) la) -> (many (List $ Named) rs2) (erased (Lockstep (Nat) (Named) f rs2) lk2))
  (let-match many rs (Cons _ r rest)
    ((Nil _)
      (let-match erased lk (LsNil _ _))
      (tail $ lockstep-unload _ _ f st (Nil _) acc la p (Nil _) (LsNil _ _))))
  (let-match erased lk (LsCons _ _ x _ xs _ q))
  (let ((many (Named) r2) (many (List $ Pair (Nat) $ Func all ctx) more))
    (match many fns _
      ((Nil _) (values r fns))
      ((Cons _ pr fr)
        (let-match many pr (MkPair _ _ _ fn))
        (match many fn _
          ((MkFunc _ _ _ _ _ _ _ _ _) (values r fr))
          ((MkAlias _ _ _ _ target) (values (target-named _ target whole) fr))))))
  (tail $ alias-named _ _ whole f (Cons _ x st) xs rest q (LRevCons _ x st xs f p) more (Cons _ r2 acc) (LsCons _ _ x r2 st acc la)))

(def-fns _ $ (many group-names : (erased (List $ List $ Nat) ctx) (many (List $ Nat) ids) (many (List $ Pair (Nat) $ Func ids ctx) fns) (many (List $ Named) rs) (erased (Lockstep (Nat) (Named) ids rs) lk) (many (Names ctx) rest) -> (many (Names (Cons (List (Nat)) ids ctx)) r))
  (let ((many rs2) (erased lk2)) $ alias-named _ _ (NmFrame _ ids rs lk rest) ids (Nil _) ids rs lk (LRevNil _ ids) fns (Nil _) (LsNil _ _))
  (NmFrame _ ids rs2 lk2 rest))

(def-fns _ $ (many addr-str : (erased (Hist Block) a) (many (Ref Block a) addr) -> (many (String) r))
  (str-cat "a" $ nat-str $ ref-pos Block _ addr))

(def-fns _ $ (many addr-rope : (erased (Hist Block) a) (many (Ref Block a) addr) -> (many (Rope) r))
  (RStr $ addr-str _ addr))

; The OCaml name of a group's member: its entry's name qualified by the group's address, since a group
; allocated twice is emitted twice.
(def-fns _ $ (many member-name : (erased (Hist Block) a) (many (Env) env) (many (Nat) id) (many (Ref Block a) g) -> (many (String) r))
  (str-cat3 (top-name env id) "_" $ addr-str _ g))

(def-fns _ $ (many top-names-onto : (erased (List $ Nat) ids st) (subterm many (List $ Nat) rest) (erased (LRevOnto (Nat) st rest ids) p) (many (Env) env) (many (Maybe $ String) suffix)
    (many (List $ Named) acc) (erased (Lockstep (Nat) (Named) st acc) la) -> (many (List $ Named) r) (erased (Lockstep (Nat) (Named) ids r) lk))
  (let-match many rest (Cons _ x rest1) ((Nil _) (tail $ lockstep-unload _ _ ids st (Nil _) acc la p (Nil _) (LsNil _ _))))
  (let ((many (Named) r)) $ match many suffix _ ((None _) (NmVal $ RStr $ top-name env x)) ((Some _ s) (NmFn (str-cat (top-name env x) s) x)))
  (tail $ top-names-onto ids (Cons _ x st) rest1 (LRevCons _ x st rest1 ids p) env suffix (Cons _ r acc) (LsCons _ _ x r st acc la)))

(def-fns _ $ (many top-names : (many (List $ Nat) ids) (many (Env) env) (many (Maybe $ String) suffix) -> (many (List $ Named) r) (erased (Lockstep (Nat) (Named) ids r) lk))
  (top-names-onto ids (Nil _) ids (LRevNil _ ids) env suffix (Nil _) (LsNil _ _)))

(def-fns _ $ (many push-names : (erased (List $ List $ Nat) ctx) (many (List $ Nat) ids) (many (Env) env) (many (Names ctx) ns) -> (many (Names (Cons (List (Nat)) ids ctx)) r))
  (let ((many rs) (erased lk)) $ top-names ids env $ None _)
  (NmFrame _ ids rs lk ns))

(def-fns _ $ (many push-fn-names : (erased (List $ List $ Nat) ctx) (many (List $ Nat) ids) (many (List $ Pair (Nat) $ Func ids ctx) fns) (many (Env) env) (many (String) suffix) (many (Names ctx) ns) -> (many (Names (Cons (List (Nat)) ids ctx)) r))
  (let ((many rs) (erased lk)) $ top-names ids env $ Some _ suffix)
  (group-names _ ids fns rs lk ns))

(def-fns _ $ (many addr-ropes-onto : (erased (Hist Block) a) (subterm many (List $ Ref Block a) vs) (many (List $ Rope) acc) -> (many (List $ Rope) rs))
  (let-match many vs (Cons _ v rest) ((Nil _) (list-rev _ acc)))
  (tail $ addr-ropes-onto _ rest $ Cons _ (addr-rope _ v) acc))

(def-fns _ $ (many addr-ropes : (erased (Hist Block) a) (many (List $ Ref Block a) vs) -> (many (List $ Rope) rs))
  (addr-ropes-onto _ vs $ Nil _))

(def-fns _ $ (many handle-decl : (many (Decls) d) (many (Nat) x) (many (Multiplicity) m) -> (many (Decls) r))
  (match many m _ ((Many) (decl-const d x)) (else d)))

(def-fns _ $ (many syn-handle-go : (subterm erased (Nat) fuel) (many (List $ Syn) xs) (erased (Nat) a b) (erased (SynsSize xs a) p)
    (many (ShowFrames b) fr) (erased (Add a b fuel) s) (many (Decls) d) -> (many (Decls) o))
  (let-match many xs (Cons _ x xr)
    ((Nil _)
      (let-match many fr (ShowPush xr2 a2 b2 _ p2 up s2) ((ShowTop) d))
      (let ((erased f) (erased t) (erased lt)) (syn-resume a b fuel a2 b2 p s s2))
      (tail $ syn-handle-go (subterm (lt-subterm f fuel lt)) f xr2 a2 b2 p2 up t d)))
  (let-match many x (RList pos items)
    (else
      (let ((erased ar) (erased f) (erased q) (erased t) (erased lt)) (syn-skip x xr a b fuel p s))
      (tail $ syn-handle-go (subterm (lt-subterm f fuel lt)) f xr ar b q fr t $ match many x (((Decls) _))
        ((RAtom _ nm) (match many nm (((Decls) _)) ((NHandle y _ hm _) (handle-decl d y hm)) (else d)))
        (else d))))
  (let ((erased m) (erased ar) (erased c) (erased f) (erased q) (erased r) (erased t) (erased u) (erased lt)) (syn-enter pos items xr a b fuel p s))
  (tail $ syn-handle-go (subterm (lt-subterm f fuel lt)) f items m c q (ShowPush xr ar b c r fr t) u d))

(def-fns _ $ (many syn-handle-decl : (many (Decls) d) (many (Syn) r) -> (many (Decls) o))
  (let ((many xs)) (Cons _ r $ Nil _))
  (let ((erased n) (erased p)) (syns-weight xs))
  (syn-handle-go n xs n (Zero) p (ShowTop) (add-zero-right n) d))

(def-fns _ $ (many const-rope : (many (Env) env) (many (Nat) x) -> (many (Rope) r))
  (let ((erased _) (many _) (many en) (many _)) $ env-store env)
  (let-match many (idmap-get _ x en) (Hit _ _ _ info _) ((Miss _ _ _ _) (RStr "(failwith \"unbound constant\")")))
  (let-match many info (MkEInfo _ _ _ s _ _ _ _))
  (match many s _ ((SHypothetical _) (RStr "(failwith \"a Hypothetical constant\")")) ((SSettled _ v _) (addr-rope _ v))))

(def-fns _ $ (many reading-rope : (many (Reading) rd) -> (many (Rope) r))
  (RStr $ match many rd _ ((MintedIs) "Ffi_core.MintedIs") ((MintedType) "Ffi_core.MintedType")))

(def-fns _ $ (many handle-rope : (many (Env) env) (many (Nat) x) (many (Reading) rd) (many (Multiplicity) m) -> (many (Rope) r))
  (rcat5 (RStr "(") (nat-rope x) (RStr "), ") (reading-rope rd) $ rcat4 (RStr ", Ffi_core.") (RStr $ match many m _ ((Erased) "Erased") ((Many) "Many") ((Once) "Unique")) (RStr ", ") $
    match many m _ ((Many) (const-rope env x)) (else (RStr "(to_any ())"))))

(def-fns _ $ (many syn-rope-leaf : (many (Env) env) (many (Rope) loc) (many (Syn) r) -> (many (Rope) o))
  (let ((many (String) k) (many (Rope) x))
    (match many r (((String) _) ((Rope) _))
      ((RAtom _ s) (match many s (((String) _) ((Rope) _))
        ((NSrc t) (values "Atom" $ rcat (RStr "Ffi_core.Src ") $ quoted t))
        ((NGen n t) (values "Atom" $ rcat5 (RStr "Ffi_core.Gen (") (z-rope n) (RStr ", ") (quoted t) $ RStr ")"))
        ((NHandle x rd m _) (values "Handle" $ handle-rope env x rd m)))) ((RNat _ n) (values "Nat" $ z-rope n)) ((RChr _ c) (values "Char" $ nat-rope $ char-code c))
      ((RString _ s) (values "Str" $ quoted s)) ((RWild _) (values "Wild" $ REmpty)) ((RList _ _) (values "List" $ REmpty))))
  (match many r (((Rope) _))
    ((RWild _) (rcat3 (RStr "(Ffi_core.Wild ") loc $ RStr ")"))
    (else (rcat5 (RStr "(Ffi_core.") (RStr k) (RStr " (") loc $ rcat3 (RStr ", ") x $ RStr "))"))))

(def-fns _ $ (many syn-rope-go : (subterm erased (Nat) fuel) (many (Env) env) (many (String) file) (many (List $ Syn) xs) (erased (Nat) a b) (erased (SynsSize xs a) p)
    (many (ShowFrames b) fr) (erased (Add a b fuel) s) (many (Bool) sep) (many (Rope) acc) -> (many (Rope) o))
  (let-match many xs (Cons _ x xr)
    ((Nil _)
      (let-match many fr (ShowPush xr2 a2 b2 _ p2 up s2) ((ShowTop) acc))
      (let ((erased f) (erased t) (erased lt)) (syn-resume a b fuel a2 b2 p s s2))
      (tail $ syn-rope-go (subterm (lt-subterm f fuel lt)) f env file xr2 a2 b2 p2 up t (BTrue) $ rcat acc $ RStr "]))")))
  (let ((many acc1)) $ match many sep (((Rope) _)) ((BTrue) (rcat acc $ RStr "; ")) ((BFalse) acc))
  (let ((many loc)) $ spot-rope file $ raw-pos x)
  (let-match many x (RList pos items)
    (else
      (let ((erased ar) (erased f) (erased q) (erased t) (erased lt)) (syn-skip x xr a b fuel p s))
      (tail $ syn-rope-go (subterm (lt-subterm f fuel lt)) f env file xr ar b q fr t (BTrue) $ rcat acc1 $ syn-rope-leaf env loc x)))
  (let ((erased m) (erased ar) (erased c) (erased f) (erased q) (erased r) (erased t) (erased u) (erased lt)) (syn-enter pos items xr a b fuel p s))
  (tail $ syn-rope-go (subterm (lt-subterm f fuel lt)) f env file items m c q (ShowPush xr ar b c r fr t) u (BFalse) $ rcat3 acc1 (RStr "(Ffi_core.List (") $ rcat loc $ RStr ", ["))

(def-fns _ $ (many syn-rope : (many (Env) env) (many (String) file) (many (Syn) r) -> (many (Rope) o))
  (let ((many xs)) (Cons _ r $ Nil _))
  (let ((erased n) (erased p)) (syns-weight xs))
  (syn-rope-go n env file xs n (Zero) p (ShowTop) (add-zero-right n) (BFalse) (REmpty)))

(def-fns _ $ (many payload-rope : (many (Env) env) (many (Payload) p) -> (many (Rope) r))
  (let-match many p (PStr s) ((PNat n) (nat-literal n)) ((PHalf n) (nat-literal n))
    ((PBytes b) (rcat3 (RStr "(to_any (Bytes.of_string ") (quoted b) $ RStr "))"))
    ((PRaw f r) (rcat3 (RStr "(to_any ") (syn-rope env f r) $ RStr ")"))
    ((PHandle x rd m _) (rcat3 (RStr "(to_any (") (handle-rope env x rd m) $ RStr "))")))
  (let ((many n) (erased _)) (str-length s))
  (rcat5 (RStr "(to_any ((") (quoted s) (RStr ", 0, ") (nat-rope n) $ RStr ") : Ffi_core.slice))"))

(def-fns _ $ (many named-rope : (many (Named) n) (many (Env) env) -> (many (Rope) r))
  (match many n _
    ((NmVal r) r)
    ((NmKnown r _) r)
    ((NmFn name _) (RStr $ str-cat3 "(to_any " name ")"))
    ((NmConst x) (const-rope env x))))

; The names of a group block's captured frames: an address's block by name, a group's members by theirs.
(def-fns _ $ (many frame-named : (erased (Hist Block) a) (erased (List $ Nat) f st f2) (subterm many (List $ Ref Block a) vs) (erased (Lockstep (Nat) (Ref Block a) f2 vs) lk)
    (erased (LRevOnto (Nat) st f2 f) p) (many (IdMap $ Named) heads) (many (List $ Named) acc) (erased (Lockstep (Nat) (Named) st acc) la) -> (many (List $ Named) rs) (erased (Lockstep (Nat) (Named) f rs) lk2))
  (let-match many vs (Cons _ v rest)
    ((Nil _)
      (let-match erased lk (LsNil _ _))
      (tail $ lockstep-unload _ _ f st (Nil _) acc la p (Nil _) (LsNil _ _))))
  (let-match erased lk (LsCons _ _ x _ xs _ q))
  (let ((many (Named) r)) $ match many (idmap-get _ (ref-pos Block _ v) heads) _ ((Hit _ _ _ n _) n) ((Miss _ _ _ _) (NmVal $ addr-rope _ v)))
  (tail $ frame-named _ f (Cons _ x st) xs rest q (LRevCons _ x st xs f p) heads (Cons _ r acc) (LsCons _ _ x r st acc la)))

(def-fns _ $ (many member-named : (erased (Hist Block) a) (erased (List $ Nat) gids st) (subterm many (List $ Nat) rest) (erased (LRevOnto (Nat) st rest gids) p) (many (Env) env) (many (Ref Block a) g)
    (many (List $ Named) acc) (erased (Lockstep (Nat) (Named) st acc) la) -> (many (List $ Named) rs) (erased (Lockstep (Nat) (Named) gids rs) lk))
  (let-match many rest (Cons _ x rest1) ((Nil _) (tail $ lockstep-unload _ _ gids st (Nil _) acc la p (Nil _) (LsNil _ _))))
  (let ((many r)) $ NmFn (member-name _ env x g) x)
  (tail $ member-named _ gids (Cons _ x st) rest1 (LRevCons _ x st rest1 gids p) env g (Cons _ r acc) (LsCons _ _ x r st acc la)))

; [inner]: the frames below the pending ones; [whole]: all of them.
(def-adts $ (FrameNamesPending : ((List $ List $ Nat) inner) ((List $ List $ Nat) whole) -> Type)
  enum
  (many FnpDone : (erased (List $ List $ Nat) whole) -> (FrameNamesPending whole whole))
  (many FnpVals : (erased (List $ List $ Nat) inner whole) (many (List $ Nat) f) (many (List $ Named) rs) (erased (Lockstep (Nat) (Named) f rs) lk)
     (many (FrameNamesPending (Cons (List (Nat)) f inner) whole) up) -> (FrameNamesPending inner whole))
  (many FnpGroup : (erased (List $ List $ Nat) inner whole) (many (List $ Nat) gids) (many (List $ Pair (Nat) $ Func gids inner) fns) (many (List $ Named) rs)
     (erased (Lockstep (Nat) (Named) gids rs) lk) (many (FrameNamesPending (Cons (List (Nat)) gids inner) whole) up) -> (FrameNamesPending inner whole)))

(def-fns _ $ (many frame-names-unload : (erased (List $ List $ Nat) inner whole) (subterm many (FrameNamesPending inner whole) up) (many (Names inner) ns) -> (many (Names whole) r))
  (match many up _
    ((FnpDone _) ns)
    ((FnpVals _ _ f rs lk up2) (tail $ frame-names-unload _ _ up2 $ NmFrame _ f rs lk ns))
    ((FnpGroup _ _ gids fns rs lk up2) (tail $ frame-names-unload _ _ up2 $ group-names _ gids fns rs lk ns))))

(def-fns _ $ (many frame-names-go : (erased (Hist Block) a) (erased (List $ List $ Nat) ctx whole) (subterm many (Frames (Ref Block a) ctx) fr) (many (Env) env) (many (IdMap $ Named) heads)
    (many (FrameNamesPending ctx whole) up) -> (many (Names whole) r))
  (match many fr _
    ((FrNil _) (frame-names-unload _ _ up $ NmNil))
    ((FrVals _ _ f vs lk rest)
      (let ((many rs) (erased lk2)) $ frame-named _ f (Nil _) f vs lk (LRevNil _ f) heads (Nil _) (LsNil _ _))
      (tail $ frame-names-go _ _ _ rest env heads $ FnpVals _ _ f rs lk2 up))
    ((FrGroup _ _ gids g grp rest)
      (let ((many rs) (erased lk2)) $ member-named _ gids (Nil _) gids (LRevNil _ gids) env g (Nil _) (LsNil _ _))
      (match many grp _ ((MkGroup _ _ fns _) (tail $ frame-names-go _ _ _ rest env heads $ FnpGroup _ _ gids fns rs lk2 up))))))

(def-fns _ $ (many frame-names : (erased (Hist Block) a) (erased (List $ List $ Nat) ctx) (many (Frames (Ref Block a) ctx) fr) (many (Env) env) (many (IdMap $ Named) heads) -> (many (Names ctx) r))
  (frame-names-go _ _ _ fr env heads $ FnpDone _))

(def-fns _ $ (many block-head : (erased (Hist Block) a) (many (Block (Ref Block a)) b) (many (Env) env) -> (many (Head) h))
  (match many b _
    ((BCtorFn _ c) (HCtor c))
    ((BFn _ g _ id) (HFn (member-name _ env id g) id))
    (else (HDyn))))

(def-fns _ $ (many const-head : (many (Env) env) (many (Nat) x) -> (many (Head) h))
  (let ((erased _) (many blk)) $ env-block env x)
  (match many blk _ ((None _) (HDyn)) ((Some _ b) (block-head _ b env))))

(def-fns _ $ (many head-of : (erased (List $ List $ Nat) ctx) (many (Code ctx many-one) f) (many (Env) env) (many (Names ctx) ns) -> (many (Head) h))
  (let-match many f (CVar _ _ p)
    ((CConst _ x) (const-head env x))
    ((CValue _ v) (block-head _ v env))
    (else (HDyn)))
  (match many (names-get _ _ p ns) _ ((NmFn name id) (HFn name id)) ((NmKnown _ h) h) ((NmConst x) (const-head env x)) ((NmVal _) (HDyn))))

; The prelude's ADT of a type name.
; The prelude's names are found in its scope, as lib/program.ml's driver finds them, however the program
; shadows them.
(def-fns _ $ (many prelude-adt : (many (Env) env) (many (String) name) -> (many (Maybe $ Adt) r))
  (let ((many env2) (many ty)) $ prelude-type env name)
  (type-adt env2 ty))

(def-fns _ $ (many prelude-ctor : (many (Env) env) (many (String) name) -> (many (Maybe $ Ctor) r))
  (let ((many env2) (many x)) $ prelude-id env name)
  (ctor-of env2 x))

(def-fns _ $ (many ffi-arms : (subterm many (List $ Ctor) ctors) (many (List $ Arm) acc) -> (many (List $ Arm) r))
  (let-match many ctors (Cons _ ctor rest) ((Nil _) (list-rev _ acc)))
  (let ((many fields)) $ field-names (ctor-arity ctor) 0)
  (let ((many body)) $ match many fields (((Rope) _)) ((Nil _) (RStr $ str-cat "Ffi_core." $ ctor-name ctor)) ((Cons _ _ _) (rcat3 (RStr $ str-cat3 "(Ffi_core." (ctor-name ctor) " (") (commas fields) $ RStr "))")))
  (tail $ ffi-arms rest $ Cons _ (MkArm (ctor-index ctor) fields body) acc))

(def-fns _ $ (many ffi-extra-of : (many (String) name) -> (many (String) label) (many (String) tname) (many (String) rest))
  (let-match many (str-eqb name "flatten") (BFalse) ((BTrue) (values "rope" "Rope" "~slice:of_any ~z:of_any ~str:to_any ")))
  (let-match many (str-eqb name "list-to-array") (BFalse) ((BTrue) (values "list" "List" "")))
  (match many (str-eqb name "array-new") (((String) _) ((String) _) ((String) _)) ((BTrue) (values "" "" "~blank:(to_any ()) ")) ((BFalse) (values "" "" ""))))

(def-fns _ $ (many ffi-view-adt : (many (String) name) (many (Env) env) -> (many (Maybe $ Adt) r))
  (let ((many _) (many tname) (many _)) $ ffi-extra-of name)
  (match many (str-is-empty tname) _ ((BTrue) (None _)) ((BFalse) (prelude-adt env tname))))

(def-fns _ $ (many ffi-extra : (many (String) name) (many (Env) env) (many (Decls) d) -> (many (Rope) r))
  (let ((many label) (many _) (many rest)) $ ffi-extra-of name)
  (match many (ffi-view-adt name env) _
    ((None _) (RStr rest))
    ((Some _ adt)
      (rcat5 (RStr "~") (RStr label) (RStr ":(fun v -> ") (dispatch-rope d 0 adt (all-live adt) (RStr "v") (ffi-arms (adt-ctors adt) $ Nil _) $ None _) $ RStr $ str-cat ") " rest))))

(def-fns _ $ (many objs : (subterm many (List $ Rope) ps) (many (List $ Rope) acc) -> (many (List $ Rope) r))
  (let-match many ps (Cons _ p rest) ((Nil _) (list-rev _ acc)))
  (tail $ objs rest $ Cons _ (rcat3 (RStr "(of_any ") p $ RStr ")") acc))

(def-fns _ $ (many outcomes-of : (many (String) name) (many (List $ Piece) ps) -> (many (List $ Nat) s))
  (let-match many (has-outcomes ps) (BTrue) ((BFalse) (Nil _)))
  (let-match many (extern-of name) (Some _ se) ((None _) (Nil _)))
  (let-match many se (MkSomeExtern _ e))
  (match many (ext-result-shape _ e) _ ((Some _ s) s) ((None _) (Nil _))))

(def-fns _ $ (many ffi-call : (many (String) name) (many (List $ Rope) params) (many (Env) env) (many (Decls) d) -> (many (Rope) r))
  (match many (find-template (decl-templates d) "fn" name 0) _
    ((Some _ ps) (templated-build d ps (outcomes-of name ps) 0 params))
    ((None _) (rcat5 (RStr "(to_any (Ffi_core.") (RStr $ sanitize name) (rcat (RStr " ") $ ffi-extra name env d) (match many params _ ((Nil _) (RStr "()")) (else (rjoin (objs params $ Nil _) " "))) $ RStr "))"))))



(def-fns _ $ (many cell-narrowed : (many (List $ Nat) shape) -> (many (Bool) r))
  (and (nat-lt (Succ (Zero)) $ list-length _ shape) $ not $ shape-wide shape))

(def-fns _ $ (many cell-view : (many (Decls) d) (many (Ctor) c) -> (many (String) ty) (many (String) k) (many (String) rest))
  (match many (ctor-tagged c) _
    ((BTrue)
      (let ((many shape)) $ ctor-shape c)
      (let-match many (shape-wide shape) (BFalse) ((BTrue) (values (shape-name d shape) (wide-name d shape) " | _ -> absurd ()")))
      (let ((many k)) $ ctor-name-at d shape $ ctor-index c)
      (match many (cell-narrowed shape) (((String) _) ((String) k2) ((String) _))
        ((BTrue) (values (str-cat "yes " $ narrow-name d shape $ live-key $ Cons _ (ctor-index c) $ Nil _) k ""))
        ((BFalse) (values (shape-name d shape) k ""))))
    ((BFalse)
      (let ((many shape)) $ Cons _ (ctor-arity c) $ Nil _)
      (values (shape-name d shape) (ctor-name-at d shape (Zero)) ""))))

(def-fns _ $ (many field-writes : (subterm many (List $ Nat) indices) (many (List $ Rope) args) (many (String) r) (many (List $ Rope) acc) -> (many (List $ Rope) ws))
  (let-match many indices (Cons _ i rest) ((Nil _) (list-rev _ acc)))
  (let-match many args (Cons _ arg more) ((Nil _) (list-rev _ acc)))
  (tail $ field-writes rest more r $ Cons _ (rcat3 (RStr $ str-cat3 r ".f" $ nat-str i) (RStr " <- ") arg) acc))

(def-fns _ $ (many field-match-rope : (many (Decls) d) (many (Ctor) c) (many (Rope) target) (many (String) r) (many (Rope) body) -> (many (Rope) w))
  (let ((many ty) (many k) (many rest)) $ cell-view d c)
  (rcat5 (RStr "(match (of_any ") target (RStr $ str-cat3 " : " ty $ str-cat3 ") with " k $ str-cat3 " " r " -> ") body $ RStr $ str-cat rest ")"))

(def-fns _ $ (many field-store-rope : (many (Decls) d) (many (Ctor) c) (many (Rope) target) (many (List $ Nat) indices) (many (List $ Rope) args) (many (String) r) -> (many (Rope) w))
  (field-match-rope d c target r $ rjoin (field-writes indices args r $ Nil _) "; "))

(def-fns _ $ (many field-read-rope : (many (Decls) d) (many (Ctor) c) (many (Rope) target) (many (Nat) index) (many (String) r) -> (many (Rope) w))
  (field-match-rope d c target r $ RStr $ str-cat3 r ".f" $ nat-str index))

(def-fns _ $ (many written-or : (many (Nat) i) (subterm many (List $ Nat) indices) (many (List $ Rope) names) (many (Rope) dflt) -> (many (Rope) w))
  (let-match many indices (Cons _ j rest) ((Nil _) dflt))
  (let-match many names (Cons _ x more) ((Nil _) dflt))
  (match many (nat-eqb i j) _ ((BTrue) x) ((BFalse) (tail $ written-or i rest more dflt))))

(def-fns _ $ (many copied-fields : (many (String) r) (subterm many (Nat) n) (many (Nat) i) (many (List $ Nat) indices) (many (List $ Rope) names) (many (List $ Rope) acc) -> (many (List $ Rope) fs))
  (let-match many n (Succ k) ((Zero) (list-rev _ acc)))
  (tail $ copied-fields r k (Succ i) indices names $ Cons _ (written-or i indices names $ RStr $ str-cat3 r ".f" $ nat-str i) acc))

; A fresh block holding [target]'s fields with the written ones in their place (lib/extract.ml's field_copy): a
; `cell-write` or an invocation on a cell at `many`.
(def-fns _ $ (many field-copy-rope : (many (Decls) d) (many (Ctor) c) (many (Rope) target) (many (List $ Nat) indices) (many (List $ Rope) args) (many (Nat) depth) -> (many (Rope) w))
  (let-match many (ctor-arity c) (Succ _) ((Zero) (plain-build d c $ Nil _)))
  (let ((many prefix)) $ str-cat "copy" $ nat-str depth)
  (let ((many names) (many binds)) $ bind-args prefix args 0)
  (let ((many r)) $ str-cat prefix "_r")
  (rcat5 (RStr $ str-cat3 "(let " prefix " = ") target (RStr " in ")
    (let-binds-rope binds $ field-match-rope d c (RStr prefix) r $ plain-build d c $ copied-fields r (ctor-arity c) 0 indices names $ Nil _) $ RStr ")"))

(def-fns _ $ (many split-imm : (many (List $ Nat) imms) (subterm many (List $ Nat) indices) (many (List $ Rope) names)
    (many (List $ Nat) bi) (many (List $ Rope) bn) (many (List $ Nat) ii) (many (List $ Rope) iname) ->
    (many (List $ Nat) bi2) (many (List $ Rope) bn2) (many (List $ Nat) ii2) (many (List $ Rope) iname2))
  (let-match many indices (Cons _ i rest) ((Nil _) (values (list-rev _ bi) (list-rev _ bn) (list-rev _ ii) (list-rev _ iname))))
  (let-match many names (Cons _ n more) ((Nil _) (values (list-rev _ bi) (list-rev _ bn) (list-rev _ ii) (list-rev _ iname))))
  (match many (list-mem-bin imms i) _
    ((BTrue) (tail $ split-imm imms rest more bi bn (Cons _ i ii) $ Cons _ n iname))
    ((BFalse) (tail $ split-imm imms rest more (Cons _ i bi) (Cons _ n bn) ii iname))))

(def-fns _ $ (many imm-stores : (many (Rope) cell) (many (Bool) wide) (subterm many (List $ Nat) indices) (many (List $ Rope) names) (many (List $ Rope) acc) -> (many (List $ Rope) ss))
  (let-match many indices (Cons _ i rest) ((Nil _) (list-rev _ acc)))
  (let-match many names (Cons _ n more) ((Nil _) (list-rev _ acc)))
  (let ((many k)) $ match many wide (((Nat) _)) ((BTrue) (Succ i)) ((BFalse) i))
  (tail $ imm-stores cell wide rest more $ Cons _ (rcat5 (RStr "Array.unsafe_set (of_any ") cell (RStr $ str-cat3 " : int array) " (nat-str k) " (of_any ") n $ RStr " : int)") acc))

(def-fns _ $ (many cell-write-rope : (many (Decls) d) (many (Ctor) c) (many (Rope) cell) (many (List $ Nat) indices) (many (List $ Rope) args) (many (List $ Nat) imms) (many (Nat) depth) -> (many (Rope) r))
  (let ((many prefix)) $ str-cat "cell" $ nat-str depth)
  (let ((many cr)) $ RStr prefix)
  (let ((many names) (many binds)) $ bind-args prefix args 0)
  (let ((many bi) (many bn) (many ii) (many iname)) $ split-imm imms indices names (Nil _) (Nil _) (Nil _) (Nil _))
  (let ((many barred)) $ match many bi (((List $ Rope) _)) ((Nil _) (Nil _)) ((Cons _ _ _) (Cons _ (field-store-rope d c cr bi bn $ str-cat prefix "_r") $ Nil _)))
  (let ((many stores) (erased _)) $ list-append _ barred $ imm-stores cr (and (ctor-tagged c) $ shape-wide $ ctor-shape c) ii iname $ Nil _)
  (let ((many body)) $ let-binds-rope binds $ match many stores (((Rope) _)) ((Nil _) cr) ((Cons _ _ _) (rcat3 (rjoin stores "; ") (RStr "; ") cr)))
  (rcat5 (RStr "(let ") cr (rcat3 (RStr " = ") cell $ RStr " in ") body $ RStr ")"))

(def-fns _ $ (many let-rope : (many (List $ Rope) xs) (many (Rope) rr) (many (Rope) body) -> (many (Rope) r))
  (match many xs _
    ((Nil _) (rcat5 (RStr "(let _ = ") rr (RStr " in ") body $ RStr ")"))
    ((Cons _ _ _) (untuple-rope xs rr body))))

(def-fns _ $ (many fusing : (erased (List $ List $ Nat) ctx) (many (List $ Nat) ids) (many (Code ctx many-one) f)
    (many (Code (Cons (List (Nat)) ids ctx) many-one) scrut) (many (Shape (Cons (List (Nat)) ids ctx)) shape) (many (Env) env) (many (Names ctx) ns) (many (Decls) d) ->
    (many (Maybe $ Template) r))
  (let-match many ids (Cons _ x more) ((Nil _) (None _)))
  (let-match many more (Nil _) ((Cons _ _ _) (None _)))
  (let-match many scrut (CVar _ y _) (else (None _)))
  (let-match many shape (ShKnown _ adt) (else (None _)))
  (let-match many (head-of _ f env ns) (HFn _ id) (else (None _)))
  (let-match many (find-entry (decl-templates d) "call" "" id) (Some _ t) ((None _) (None _)))
  (let-match many t (MkTemplate _ _ _ _ outcomes))
  (match many (and (nat-eqb x y) $ and (not $ list-is-empty _ outcomes) $ nat-list-eq outcomes $ adt-shape adt) _
    ((BTrue) (Some _ t))
    ((BFalse) (None _))))

; ---- Code and blocks as OCaml; every piece recurses on the piece it writes.

(def-fns _
  ((many emit-code : (erased (List $ List $ Nat) ctx) (erased (List $ Multiplicity) ms) (subterm many (Code ctx ms) code) (many (Env) env) (many (Names ctx) ns) (many (Decls) d) -> (many (Rope) r))
    (match many code _
      ((CVar _ _ p) (named-rope (names-get _ _ p ns) env))
      ((CConst _ x) (const-rope env x))
      ((CValue _ v) (tail $ block-rope _ v env d))
      ((CErased _ _) (RStr "(to_any ())"))
      ((CValues _ _ cs _) (values-rope (names-depth _ ns) $ notail $ emit-codes _ cs env ns d $ Nil _))
      ((CApp _ _ f args _)
        (let ((many ars)) $ notail $ emit-codes _ args env ns d $ Nil _)
        (match many (head-of _ f env ns) _
          ((HCtor c) (build-rope d (names-depth _ ns) c ars))
          ((HFn name id)
            (let-match many (find-entry (decl-templates d) "call" "" id) (Some _ t)
              ((None _) (rcat3 (RStr $ str-cat "(" name) (rcat (RStr " ") $ args-rope ars) $ RStr ")")))
            (let-match many t (MkTemplate _ _ _ ps outcomes))
            (templated-build d ps outcomes (names-depth _ ns) ars))
          ((HDyn)
            (let ((many fr)) $ notail $ emit-code _ _ f env ns d)
            (dyn-call fr ars))))
      ((CLet _ _ _ ids _ rhs rest)
        (let ((many ns2)) $ push-names _ ids env ns)
        (let ((many xs)) $ names-of-ids ids env)
        (let-match many rhs (CApp _ _ f args _) (else (let-rope xs (notail $ emit-code _ _ rhs env ns d) $ notail $ emit-code _ _ rest env ns2 d)))
        (let-match many rest (CMatch _ _ scrut shape branches dfl live) (else (let-rope xs (notail $ emit-code _ _ rhs env ns d) $ notail $ emit-code _ _ rest env ns2 d)))
        (let-match many (fusing _ ids f scrut shape env ns d) (Some _ t) ((None _) (let-rope xs (notail $ emit-code _ _ rhs env ns d) $ notail $ emit-code _ _ rest env ns2 d)))
        (let-match many t (MkTemplate _ _ _ ps outcomes))
        (let ((many ars)) $ notail $ emit-codes _ args env ns d $ Nil _)
        (let ((many arms)) $ notail $ emit-arms _ _ branches env ns2 d $ Nil _)
        (let ((many (Maybe $ Rope) dr)) (match many dfl _ ((None _) (None _)) ((Some _ dd) (Some _ $ notail $ emit-code _ _ dd env (push-names _ (Nil _) env ns2) d))))
        (templated-fused d ps (names-depth _ ns) ars outcomes live (list-nth-or _ xs 0 $ RStr "_") arms dr))
      ((CLetRec _ _ _ g rest)
        (let-match many g (MkGroup _ ids fns _))
        (let ((many ns3)) $ push-fn-names _ ids fns env "" ns)
        (match many (notail $ emit-group _ _ fns env ns3 d "" $ Nil _) _
          ((Nil _) (tail $ emit-code _ _ rest env ns3 d))
          ((Cons _ f1 more) (rcat5 (RStr "(let rec ") (rjoin (Cons _ f1 more) "\nand ") (RStr " in ") (notail $ emit-code _ _ rest env ns3 d) $ RStr ")"))))
      ((CMatch _ _ scrut shape branches dfl live)
        (let ((many (Maybe $ Rope) dr)) (match many dfl _ ((None _) (None _)) ((Some _ dd) (Some _ $ notail $ emit-code _ _ dd env (push-names _ (Nil _) env ns) d))))
        (let-match many shape (ShHeld _ mcode adt)
          ((ShKnown _ adt) (dispatch-rope d (names-depth _ ns) adt live (notail $ emit-code _ _ scrut env ns d) (notail $ emit-arms _ _ branches env ns d $ Nil _) dr))
          ((ShNone _) (default-rope dr)))
        (let ((many sr)) $ rcat5 (RStr "((of_any ") (notail $ emit-code _ _ mcode env ns d) (RStr " : Obj.t -> Obj.t) ") (notail $ emit-code _ _ scrut env ns d) $ RStr ")")
        (dispatch-rope d (names-depth _ ns) adt live sr (notail $ emit-arms _ _ branches env ns d $ Nil _) dr))

      ((CCellAlloc _ ctor slots) (plain-build d ctor $ notail $ emit-codes _ slots env ns d $ Nil _))
      ((CCellWrite _ k2 cell slots imms)
        (let ((many indices) (many args)) $ notail $ emit-slots _ slots env ns d (Nil _) $ Nil _)
        (cell-write-rope d k2 (notail $ emit-code _ _ cell env ns d) indices args imms $ names-depth _ ns))
      ((CCellCopy _ k2 cell slots)
        (let ((many indices) (many args)) $ notail $ emit-slots _ slots env ns d (Nil _) $ Nil _)
        (field-copy-rope d k2 (notail $ emit-code _ _ cell env ns d) indices args $ names-depth _ ns))
      ((CCellRead _ k2 index cell)
        (field-read-rope d k2 (notail $ emit-code _ _ cell env ns d) index $ str-cat3 "cell" (nat-str $ names-depth _ ns) "_r"))
      ((CWorldDo _ req) (rcat3 (RStr "(driver.Driver_core.perform world ") (notail $ emit-code _ _ req env ns d) $ RStr ")"))
      ((CPrim _ _ p args)
        (let ((many hs)) $ notail $ emit-codes _ args env ns d $ Nil _)
        (let-match many hs (Cons _ h hidden) ((Nil _) (rcat3 (RStr "(failwith ") (quoted $ no-macro-world p) $ RStr ")")))
        (let ((many no-ctors)) (RStr "(failwith \"`slot-eq` with no constructors\")"))
        (let-match many (sp-eq p $ SpExpr $ ExSlotEq) (BFalse)
          ((BTrue)
            (let-match many hidden (Cons _ b q1) ((Nil _) no-ctors))
            (let-match many q1 (Cons _ none q2) ((Nil _) no-ctors))
            (let-match many q2 (Cons _ some _) ((Nil _) no-ctors))
            (rcat5 (rcat3 (RStr "(if ") h $ RStr " == ") b (RStr " then ") some $ rcat3 (RStr " else ") none $ RStr ")")))
        (let-match many (sp-eq p $ SpExpr $ ExSettledValue) (BFalse) ((BTrue) (rcat3 (RStr "(let (_, _, _, v) = (of_any ") h $ RStr " : int * Ffi_core.reading * Ffi_core.mult * Obj.t) in v)")))
        (let-match many (sp-eq p $ SpExpr $ ExSettledErase) (BFalse)
          ((BTrue) (rcat3 (RStr "(to_any (let (x, r, _, _) = (of_any ") h $ RStr " : int * Ffi_core.reading * Ffi_core.mult * Obj.t) in (x, r, Ffi_core.Erased, to_any ())))")))
        (let-match many (sp-eq p $ SpExpr $ ExSettledType) (BFalse)
          ((BTrue) (rcat5 (RStr "(to_any (match (of_any ") h (RStr " : int * Ffi_core.reading * Ffi_core.mult * Obj.t) with (x, Ffi_core.MintedIs, _, _) -> (x, Ffi_core.MintedType, Ffi_core.Erased, to_any ()) | _ -> (") (handle-rope env type-id (MintedIs) (Erased)) $ RStr ")))")))
        (let-match many (sp-eq p $ SpExpr $ ExSettledMult) (BTrue) ((BFalse) (rcat3 (RStr "(failwith ") (quoted $ no-macro-world p) $ RStr ")")))
        (let-match many hidden (Cons _ ce r1) ((Nil _) (RStr "(failwith \"`settled-mult` with no constructors\")")))
        (let-match many r1 (Cons _ cm r2) ((Nil _) (RStr "(failwith \"`settled-mult` with no constructors\")")))
        (let-match many r2 (Cons _ cu _) ((Nil _) (RStr "(failwith \"`settled-mult` with no constructors\")")))
        (rcat5 (rcat3 (RStr "(match (of_any ") h $ RStr " : int * Ffi_core.reading * Ffi_core.mult * Obj.t) with (_, _, Ffi_core.Erased, _) -> ") ce (RStr " | (_, _, Ffi_core.Many, _) -> ") cm $ rcat3 (RStr " | _ -> ") cu $ RStr ")"))
      ((CAbsurd _ _) (RStr "(absurd ())"))
      ((CError _ _ m) (rcat3 (RStr "(failwith ") (quoted m) $ RStr ")"))))

  ((many emit-codes : (erased (List $ List $ Nat) ctx) (subterm many (List $ Code ctx many-one) cs) (many (Env) env) (many (Names ctx) ns) (many (Decls) d) (many (List $ Rope) acc) -> (many (List $ Rope) rs))
    (let-match many cs (Cons _ c rest) ((Nil _) (list-rev _ acc)))
    (tail $ emit-codes _ rest env ns d $ Cons _ (notail $ emit-code _ _ c env ns d) acc))

  ((many emit-slots : (erased (List $ List $ Nat) ctx) (subterm many (List $ Pair (Nat) $ Code ctx many-one) slots) (many (Env) env) (many (Names ctx) ns) (many (Decls) d)
      (many (List $ Nat) indices) (many (List $ Rope) args) -> (many (List $ Nat) indices2) (many (List $ Rope) args2))
    (let-match many slots (Cons _ slot rest) ((Nil _) (values (list-rev _ indices) $ list-rev _ args)))
    (let-match many slot (MkPair _ _ index code))
    (tail $ emit-slots _ rest env ns d (Cons _ index indices) $ Cons _ (notail $ emit-code _ _ code env ns d) args))

  ((many emit-arms : (erased (List $ List $ Nat) ctx) (erased (List $ Multiplicity) ns2) (subterm many (List $ Branch ctx ns2) bs) (many (Env) env) (many (Names ctx) ns) (many (Decls) d) (many (List $ Arm) acc) -> (many (List $ Arm) r))
    (let-match many bs (Cons _ b rest) ((Nil _) (list-rev _ acc)))
    (let-match many b (MkBranch _ _ disc ids body))
    (tail $ emit-arms _ _ rest env ns d $ Cons _ (MkArm disc (names-of-ids ids env) $ notail $ emit-code _ _ body env (push-names _ ids env ns) d) acc))

  ; The definitions of a group, each named by its entry and the suffix.
  ((many emit-group : (erased (List $ Nat) gids) (erased (List $ List $ Nat) ctx) (subterm many (List $ Pair (Nat) $ Func gids ctx) fns) (many (Env) env) (many (Names (Cons (List (Nat)) gids ctx)) ns) (many (Decls) d) (many (String) suffix)
      (many (List $ Rope) acc) -> (many (List $ Rope) r))
    (let-match many fns (Cons _ p rest) ((Nil _) (list-rev _ acc)))
    (let-match many p (MkPair _ _ id fn))
    (tail $ emit-group _ _ rest env ns d suffix $ match many fn (((List $ Rope) _))
      ((MkFunc _ _ _ _ _ _ _ _ _) (Cons _ (rcat3 (RStr $ str-cat (top-name env id) suffix) (RStr " ") $ notail $ emit-fn _ _ fn env ns d) acc))
      ((MkAlias _ _ _ _ _) acc)))

  ; A function's parameters and body; an extern one is the host's, over its parameters unboxed.
  ((many emit-fn : (erased (List $ Nat) gids) (erased (List $ List $ Nat) ctx) (subterm many (Func gids ctx) fn) (many (Env) env) (many (Names (Cons (List (Nat)) gids ctx)) ns) (many (Decls) d) -> (many (Rope) r))
    (let-match many fn (MkFunc _ _ _ _ _ params body impl _) ((MkAlias _ _ _ _ _) (REmpty)))
    (let ((many ps)) $ names-of-ids params env)
    (let ((many (Rope) b))
      (match many impl _
        ((Some _ im)
          (let-match many im (MkImpl se _))
          (match many se (((Rope) _)) ((MkSomeExtern _ e) (ffi-call (ext-name _ e) ps env d))))
        ((None _) (notail $ emit-code _ _ body env (push-names _ params env ns) d))))
    (rcat3 (params-rope ps) (RStr " : Obj.t = ") b))

  ; A block as one OCaml value, its addresses by name; a function value is its member's closure.
  ((many block-rope : (erased (Hist Block) a) (subterm many (Block (Ref Block a)) b) (many (Env) env) (many (Decls) d) -> (many (Rope) r))
    (match many b _
      ((BTag _ c fields) (build-rope d 0 c $ addr-ropes _ fields))
      ((BTup _ fields) (tuple-rope $ addr-ropes _ fields))
      ((BExt _ p) (payload-rope env p))
      ((BArray _ n es) (rcat3 (RStr "(to_any [|") (rjoin (addr-ropes _ $ idmap-prefix _ es n $ Nil _) "; ") $ RStr "|])"))
      ((BSlots _ n ks _) (rcat3 (RStr "(to_any (let t = Ffi_core.slots_new () in List.iter (fun k -> ignore (Ffi_core.slots_add t k)) [ ") (rjoin (addr-ropes _ $ idmap-prefix _ ks n $ Nil _) "; ") $ RStr " ]; t))"))
      ((BCtorFn _ c) (ctor-fn-rope d c))
      ((BMat _ adt) (matchable-rope adt d))
      ((BGroup _ _ _ _ _) (RStr "(failwith \"a group as a closed value\")"))
      ((BFn _ g _ id) (RStr $ str-cat3 "(to_any " (member-name _ env id g) ")"))
      ((BToken _) (RStr "(to_any ())"))
      ((BError _ m) (rcat3 (RStr "(failwith ") (quoted m) $ RStr ")")))))

; ---- The declarations: found by a walk over every block of the store and the code it holds, then written
; ahead of the blocks; the narrowed copies come before the shapes, so a bare constructor names the shape's.

(def-fns _ $ (many collect-ctor : (many (Ctor) c) (many (Decls) d) -> (many (Decls) r))
  (let-match many (ctor-tagged c) (BFalse) ((BTrue) (decl-shape d $ ctor-shape c)))
  (match many (ctor-newtype c) _
    ((BTrue) d)
    ((BFalse) (decl-shape d $ Cons _ (ctor-arity c) $ Nil _))))

(def-fns _ $ (many collect-cell : (many (Ctor) c) (many (Decls) d) -> (many (Decls) r))
  (let-match many (ctor-tagged c) (BTrue) ((BFalse) (collect-ctor c d)))
  (let ((many shape)) $ ctor-shape c)
  (match many (cell-narrowed shape) (((Decls) _))
    ((BTrue) (decl-narrow d shape $ live-key $ Cons _ (ctor-index c) $ Nil _))
    ((BFalse) (decl-shape d shape))))

(def-fns _ $ (many collect-ctors : (subterm many (List $ Ctor) cs) (many (Decls) d) -> (many (Decls) r))
  (match many cs _
    ((Nil _) d)
    ((Cons _ c rest) (tail $ collect-ctors rest $ collect-ctor c d))))

; An extern type's shape is declared too, as the target of its Matchable's unwrap.
(def-fns _ $ (many collect-adt : (many (Adt) adt) (many (Decls) d) -> (many (Decls) r))
  (match many (adt-tagged adt) _ ((BTrue) (decl-shape d $ adt-shape adt)) ((BFalse) (collect-ctors (adt-ctors adt) d))))

(def-fns _ $ (many collect-match : (many (Adt) adt) (many (List $ Nat) live) (many (Decls) d) -> (many (Decls) r))
  (let-match many (adt-tagged adt) (BTrue) ((BFalse) (collect-adt adt d)))
  (match many (narrowed adt live) _
    ((BTrue) (decl-narrow d (adt-shape adt) $ live-key live))
    ((BFalse) (decl-shape d $ adt-shape adt))))

(def-fns _
  ((many collect-code : (erased (List $ List $ Nat) ctx) (erased (List $ Multiplicity) ms) (subterm many (Code ctx ms) code) (many (Env) env) (many (Decls) d) -> (many (Decls) r))
    (let-match many code (CMatch _ _ scrut shape branches dfl live)
      ((CValue _ v) (tail $ collect-block _ v env d))
      ((CValues _ _ cs _) (tail $ collect-codes _ cs env d))
      ((CApp _ _ f args _) (tail $ collect-codes _ args env $ notail $ collect-code _ _ f env d))
      ((CCellAlloc _ ctor slots) (tail $ collect-codes _ slots env $ collect-ctor ctor d))
      ((CCellWrite _ k2 cell slots _) (tail $ collect-slots _ slots env $ notail $ collect-code _ _ cell env $ collect-cell k2 d))
      ((CCellCopy _ k2 cell slots) (tail $ collect-slots _ slots env $ notail $ collect-code _ _ cell env $ collect-cell k2 $ collect-ctor k2 d))
      ((CCellRead _ k2 _ cell) (tail $ collect-code _ _ cell env $ collect-cell k2 d))
      ((CWorldDo _ req) (tail $ collect-code _ _ req env d))
      ((CPrim _ _ _ args) (tail $ collect-codes _ args env d))
      ((CLet _ _ _ _ _ rhs rest) (tail $ collect-code _ _ rest env $ notail $ collect-code _ _ rhs env d))
      ((CLetRec _ _ _ g rest) (match many g _ ((MkGroup _ _ fns _) (tail $ collect-code _ _ rest env $ notail $ collect-group _ _ fns env d))))
      ((CConst _ x) (decl-const d x))
      (else d))
    (let ((many d1)) $ notail $ collect-code _ _ scrut env d)
    (let ((many (Decls) d2))
      (match many shape _
        ((ShKnown _ adt) (collect-match adt live d1))
        ((ShHeld _ mcode adt) (collect-match adt live $ notail $ collect-code _ _ mcode env d1))
        ((ShNone _) d1)))
    (let ((many d3)) $ notail $ collect-branches _ _ branches env d2)
    (match many dfl _ ((None _) d3) ((Some _ dd) (tail $ collect-code _ _ dd env d3))))

  ((many collect-codes : (erased (List $ List $ Nat) ctx) (subterm many (List $ Code ctx many-one) cs) (many (Env) env) (many (Decls) d) -> (many (Decls) r))
    (match many cs _
      ((Nil _) d)
      ((Cons _ c rest) (tail $ collect-codes _ rest env $ notail $ collect-code _ _ c env d))))


  ((many collect-slots : (erased (List $ List $ Nat) ctx) (subterm many (List $ Pair (Nat) $ Code ctx many-one) slots) (many (Env) env) (many (Decls) d) -> (many (Decls) r))
    (let-match many slots (Cons _ slot rest)
      ((Nil _) d))
    (match many slot _ ((MkPair _ _ _ code) (tail $ collect-slots _ rest env $ notail $ collect-code _ _ code env d))))

  ((many collect-branches : (erased (List $ List $ Nat) ctx) (erased (List $ Multiplicity) ns2) (subterm many (List $ Branch ctx ns2) bs) (many (Env) env) (many (Decls) d) -> (many (Decls) r))
    (let-match many bs (Cons _ b rest)
      ((Nil _) d))
    (match many b _ ((MkBranch _ _ _ _ body) (tail $ collect-branches _ _ rest env $ notail $ collect-code _ _ body env d))))

  ((many collect-group : (erased (List $ Nat) gids) (erased (List $ List $ Nat) ctx) (subterm many (List $ Pair (Nat) $ Func gids ctx) fns) (many (Env) env) (many (Decls) d) -> (many (Decls) r))
    (let-match many fns (Cons _ p rest) ((Nil _) d))
    (let-match many p (MkPair _ _ _ fn))
    (let-match many fn (MkFunc _ _ _ _ fid _ body impl _) ((MkAlias _ _ _ _ target) (tail $ collect-group _ _ rest env $ notail $ collect-code _ _ target env d)))
    (let ((many (Decls) d1))
      (match many impl _
        ((None _) (notail $ collect-code _ _ body env d))
        ((Some _ im)
          (let-match many im (MkImpl se _))
          (let-match many se (MkSomeExtern _ e))
          (let-match many (find-template (decl-templates d) "fn" (ext-name _ e) 0) (None _)
            ((Some _ ps) (decl-call-template d fid ps $ outcomes-of (ext-name _ e) ps)))
          (let-match many (ffi-view-adt (ext-name _ e) env) (Some _ adt) ((None _) d))
          (collect-match adt (all-live adt) d))))
    (tail $ collect-group _ _ rest env d1))

  ((many collect-block : (erased (Hist Block) a) (subterm many (Block (Ref Block a)) b) (many (Env) env) (many (Decls) d) -> (many (Decls) r))
    (let-match many b (BGroup _ _ _ g _)
      ((BTag _ c _) (collect-ctor c d))
      ((BCtorFn _ c) (collect-ctor c d))
      ((BMat _ adt) (collect-adt adt d))
      ((BExt _ p) (match many p _ ((PHandle x _ m _) (handle-decl d x m)) ((PRaw _ r) (syn-handle-decl d r)) (else d)))
      (else d))
    (match many g _ ((MkGroup _ _ fns _) (tail $ collect-group _ _ fns env d)))))



(def-fns _ $ (many ctor-decls : (many (Decls) d) (many (List $ Nat) s) (many (Bool) wide) (many (List $ Rope) last) (subterm many (List $ Nat) arities) (many (Nat) i) (many (List $ Rope) acc) -> (many (List $ Rope) r))
  (let-match many arities (Cons _ n rest) ((Nil _) (list-rev-onto _ acc last)))
  (tail $ ctor-decls d s wide last rest (Succ i) $ match many n (((List $ Rope) _))
    ((Zero) (Cons _ (RStr $ ctor-name-at d s i) acc))
    ((Succ _) (match many wide (((List $ Rope) _))
      ((BTrue) acc)
      ((BFalse) (Cons _ (rcat3 (RStr $ str-cat (ctor-name-at d s i) " of { ") (rjoin (record-types n 0 $ Nil _) "; ") $ RStr " }") acc))))))

(def-fns _ $ (many shape-decls : (many (Decls) d) (subterm many (List $ List $ Nat) ss) (many (Bool) first) (many (Rope) acc) -> (many (Rope) r))
  (let-match many ss (Cons _ s rest) ((Nil _) acc))
  (let ((many wide)) $ shape-wide s)
  (let ((many shared)) $ match many wide (((List $ Rope) _))
    ((BTrue) (Cons _ (rcat3 (RStr $ str-cat (wide-name d s) " of { d : int; ") (rjoin (record-types (widest s 0) 0 $ Nil _) "; ") $ RStr " }") $ Nil _))
    ((BFalse) (Nil _)))
  (tail $ shape-decls d rest (BFalse) $ rcat acc $ rcat5 (RStr $ match many first (((String) _)) ((BTrue) "type ") ((BFalse) "and ")) (RStr $ shape-name d s) (RStr " = ") (rjoin (ctor-decls d s wide shared s 0 $ Nil _) " | ") $ RStr "\n"))

(def-fns _ $ (many narrow-ctors : (many (Decls) d) (many (List $ Nat) s) (many (List $ Nat) live) (many (String) name) (subterm many (List $ Nat) arities) (many (Nat) i) (many (Rope) acc) -> (many (Rope) r))
  (let-match many arities (Cons _ n rest) ((Nil _) acc))
  (let ((many (Rope) sep)) $ match many rest _ ((Nil _) (REmpty)) ((Cons _ _ _) (RStr " | ")))
  (let ((many (String) idx)) $ match many (list-mem-bin live i) _ ((BTrue) "yes ") ((BFalse) "no "))
  (let ((many (Rope) fields)) $ match many n _ ((Zero) (REmpty)) ((Succ _) (rcat3 (RStr "{ ") (rjoin (record-types n 0 $ Nil _) "; ") $ RStr " } -> ")))
  (tail $ narrow-ctors d s live name rest (Succ i) $ rcat acc $ rcat4 (RStr $ str-cat (ctor-name-at d s i) " : ") fields (RStr $ str-cat idx name) sep))

(def-fns _ $ (many narrow-decls : (many (Decls) d) (subterm many (List $ Narrow) ns) (many (Rope) acc) -> (many (Rope) r))
  (let-match many ns (Cons _ n rest) ((Nil _) acc))
  (let-match many n (MkNarrow s live))
  (let ((many name)) $ narrow-name d s live)
  (tail $ narrow-decls d rest $ rcat acc $ rcat3 (RStr $ str-cat3 "type _ " name " = ") (narrow-ctors d s live name s 0 $ REmpty) $ RStr "\n"))

(def-fns _ $ (many decls-rope : (many (Decls) d) -> (many (Rope) r))
  (match many d _
    ((MkDecls shapes2 narrows _ _) (rcat (narrow-decls d narrows $ REmpty) $ shape-decls d shapes2 (BTrue) $ REmpty))))

; ---- The walk from the roots: what a Settled or a final reaches, each value once. The worklist is
; tail recursive, which the seen set pays for: a stamp is below the store's next stamp, the trie
; holds at most that many keys (base.sl's bounded-le), so the keys it still lacks is a measure that
; strictly drops every time a fresh value is enqueued. That measure and the worklist are the two
; components of the decrease, in that order.

(def-fns _ $ (many frames-refs : (erased (Hist Block) a) (erased (List $ List $ Nat) ctx)
    (subterm many (Frames (Ref Block a) ctx) fr) (many (List $ Ref Block a) acc) -> (many (List $ Ref Block a) r))
  (match many fr _
    ((FrNil _) acc)
    ((FrVals _ _ _ vs _ rest) (tail (frames-refs _ _ rest (rev-onto _ vs acc))))
    ((FrGroup _ _ _ g _ rest) (tail (frames-refs _ _ rest (Cons _ g acc))))))

(def-fns _ $ (many block-refs : (erased (Hist Block) a) (many (Block (Ref Block a)) b) -> (many (List $ Ref Block a) r))
  (match many b _
    ((BTag _ _ fields) fields)
    ((BArray _ n es) (idmap-prefix _ es n $ Nil _))
    ((BSlots _ n ks _) (idmap-prefix _ ks n $ Nil _))
    ((BTup _ fields) fields)
    ((BFn _ g _ _) (Cons _ g $ Nil _))
    ((BGroup _ _ _ _ fr) (frames-refs _ _ fr (Nil _)))
    (else (Nil _))))

(def-fns _ $ (many settled-refs : (erased (Hist Block) hs) (many (IdMap $ EInfo hs) en) (subterm many (List $ Nat) ids)
    (many (List $ Ref Block hs) acc) -> (many (List $ Ref Block hs) r))
  (let-match many ids (Cons _ x rest) ((Nil _) acc))
  (let ((many acc1))
    (match many (idmap-get _ x en) (((List $ Ref Block hs) _))
      ((Miss _ _ _ _) acc)
      ((Hit _ _ _ info _)
        (let-match many info (MkEInfo _ _ _ st _ _ _ _))
        (match many st (((List $ Ref Block hs) _))
          ((SHypothetical _) acc)
          ((SSettled _ v _) (Cons _ v acc))))))
  (tail $ settled-refs _ en rest acc1))

; [rest] the stamps the seen set still lacks, [work] the worklist; the call in each branch decreases
; the first of those two that it can.
(def-fns _ $ (many trace-loop : (erased (Hist Block) hs) (erased (Nat) bound) (erased (Len Block hs bound) lb) (many (Store Block hs) hp)
    (erased (Nat) size) (subterm erased (Nat) rest) (erased (Add size rest bound) sum)
    (many (IdMap $ Unit) seen) (erased (Bounded (Unit) seen size bound) bd)
    (subterm many (List $ Ref Block hs) work) (many (List $ Ref Block hs) acc) (many (List $ Ref Block hs) reached)
    (many (Env) env) (many (IdMap $ EInfo hs) en) (many (Decls) d) -> (many (List $ Ref Block hs) acc2) (many (List $ Ref Block hs) reached2) (many (Decls) d2))
  (let-match many work (Cons _ at2 wrest) ((Nil _) (values acc reached d)))
  (let ((many k) (erased lk)) (ref-key Block _ bound lb at2))
  (let-match many (idmap-get _ k seen) (Miss _ _ _ ab)
    ((Hit _ _ _ _ _) (tail (trace-loop _ bound lb hp size rest sum seen bd wrest acc reached env en d))))
  (let ((many seen2) (erased rest2) (erased bd2) (erased sum2) (erased less))
    (seen-add (Unit) k (MkUnit) seen size rest bound bd sum ab lk))
  (let ((erased rs) (many blk) (erased tsf)) $ store-read Block hs hp at2)
  (let ((many kids)) (block-refs _ blk))
  (let ((erased _) (erased pk)) (refs-widen Block rs hs tsf kids))
  (let ((many d3) (many cids)) $ decl-take-consts $ collect-block _ blk env d)
  (tail (trace-loop _ bound lb hp (Succ size) (subterm (lt-subterm rest2 rest less)) rest2 sum2 seen2 bd2
          (rev-onto _ (coerce kids pk) $ settled-refs _ en cids wrest) (Cons _ at2 acc) (settled-refs _ en cids reached) env en d3)))

; A group's block is its members' top-level let rec over the names of the frames it closed over.
(def-fns _ $ (many block-let : (erased (Hist Block) hs) (many (Ref Block hs) addr) (erased (Hist Block) a) (subterm many (Block (Ref Block a)) b) (many (Env) env) (many (IdMap $ Named) heads) (many (Decls) d) -> (many (Rope) r))
  (let-match many b (BGroup _ _ _ g env2)
    (else (rcat5 (RStr "let ") (addr-rope _ addr) (RStr " : Obj.t = ") (block-rope _ b env d) $ RStr "\n")))
  (let-match many g (MkGroup _ ids fns _))
  (let ((many suffix)) $ str-cat "_" $ addr-str _ addr)
  (match many (emit-group _ _ fns env (push-fn-names _ ids fns env suffix $ frame-names _ _ env2 env heads) d suffix $ Nil _) _
    ((Nil _) (REmpty))
    ((Cons _ f1 more) (rcat3 (RStr "let rec ") (rjoin (Cons _ f1 more) "\nand ") $ RStr "\n"))))

(def-lvl REF-CMP)

(let ((erased REF-SORT-L) (many ref-sort)) (sort-factory REF-CMP))

(def-fns _ $ (many blank-words : (subterm many (Nat) n) (many (List $ Rope) acc) -> (many (List $ Rope) r))
  (match many n _ ((Zero) acc) ((Succ k) (tail $ blank-words k $ Cons _ (RStr "(to_any ())") acc))))

(def-fns _ $ (many fill-chunks : (subterm many (List $ Rope) fills) (many (Nat) k) (many (Nat) n) (many (Rope) acc) -> (many (Rope) r))
  (let-match many fills (Cons _ f rest) ((Nil _) acc))
  (let ((many name)) $ str-cat "fill_" $ nat-str k)
  (let ((many (Rope) start)) $ match many n _ ((Zero) (RStr $ str-cat3 "let[@inline never] " name " () =\n  ")) (else (REmpty)))
  (let ((many (Bool) more)) $ match many rest _ ((Nil _) (BFalse)) ((Cons _ _ _) (nat-lt (Succ n) 100)))
  (let ((many acc2)) $ rcat3 acc start f)
  (match many more _
    ((BTrue) (tail $ fill-chunks rest k (Succ n) $ rcat acc2 $ RStr ";\n  "))
    ((BFalse) (tail $ fill-chunks rest (Succ k) 0 $ rcat acc2 $ RStr $ str-cat3 "\nlet () = " name " ()\n"))))

(def-adts
  ((HeapRole : -> Type)
    enum
    (many RoleData : -> (HeapRole))
    (many RoleImm : (many (Nat) n) -> (HeapRole))
    (many RoleDef : -> (HeapRole)))
  ((HeapSrc : -> Type)
    enum
    (many SrcAt : (many (Nat) i) -> (HeapSrc))
    (many SrcImm : (many (Nat) n) -> (HeapSrc)))
  ((HeapKind : -> Type)
    enum
    (many KindSized : (many (Nat) code) (many (Nat) n) -> (HeapKind))
    (many KindText : (many (Nat) code) (many (String) s) -> (HeapKind))
    (many KindThunk : (many (String) e) -> (HeapKind))))

(def-fns _ $ (many heap-role : (erased (Hist Block) a) (many (Block (Ref Block a)) b) -> (many (HeapRole) r))
  (let-match many b (BExt _ p)
    ((BToken _) (RoleImm 0))
    ((BTag _ _ _) (RoleData)) ((BArray _ _ _) (RoleData)) ((BSlots _ _ _ _) (RoleData)) ((BTup _ _) (RoleData))
    (else (RoleDef)))
  (let ((many (Maybe $ Nat) number)) $ match many p _ ((PNat n) (Some _ n)) ((PHalf n) (Some _ n)) (else (None _)))
  (let-match many number (Some _ n) ((None _) (match many p _ ((PStr _) (RoleData)) ((PBytes _) (RoleData)) (else (RoleDef)))))
  (match many (nat-lt n 4611686018427387904) _ ((BTrue) (RoleImm n)) ((BFalse) (RoleData))))

(def-fns _ $ (many heap-text : (erased (Hist Block) a) (many (Block (Ref Block a)) b) -> (many (Maybe $ HeapKind) r))
  (let-match many (heap-role _ b) (RoleData) (else (None _)))
  (let-match many b (BExt _ p) (else (None _)))
  (match many p _ ((PBytes s) (Some _ $ KindText 1 s)) ((PStr s) (Some _ $ KindText 2 s)) ((PNat n) (Some _ $ KindText 3 $ nat-str n)) ((PHalf n) (Some _ $ KindText 3 $ nat-str n)) (else (None _))))

(def-fns _ $ (many text-key : (many (Maybe $ HeapKind) k) -> (many (Maybe $ String) r))
  (let-match many k (Some _ kind) ((None _) (None _)))
  (let-match many kind (KindText code s) (else (None _)))
  (match many (nat-eqb code 1) _ ((BTrue) (None _)) ((BFalse) (Some _ $ str-cat3 (nat-str code) " " s))))

(def-fns _ $ (many refs-mark : (erased (Hist Block) a) (subterm many (List $ Ref Block a) rs) (many (IdMap $ Unit) acc) -> (many (IdMap $ Unit) r))
  (let-match many rs (Cons _ x rest) ((Nil _) acc))
  (tail $ refs-mark _ rest $ idmap-set _ (ref-pos Block _ x) (MkUnit) acc))

(def-fns _ $ (many heap-index : (erased (Hist Block) hs) (many (Store Block hs) hp) (subterm many (List $ Ref Block hs) order) (many (Nat) i) (many (Env) env) (many (NameMap $ Nat) texts)
    (many (IdMap $ HeapSrc) index) (many (IdMap $ Unit) reached) (many (IdMap $ Named) heads)
    -> (many (IdMap $ HeapSrc) index2) (many (IdMap $ Unit) reached2) (many (IdMap $ Named) heads2))
  (let-match many order (Cons _ at2 rest) ((Nil _) (values index reached heads)))
  (let ((erased _) (many blk) (erased _)) $ store-read Block hs hp at2)
  (let ((many pos)) $ ref-pos Block _ at2)
  (let ((many (Maybe $ Nat) old) (many (NameMap $ Nat) texts2))
    (match many (text-key $ heap-text _ blk) _
      ((None _) (values (None _) texts))
      ((Some _ k) (match many (nm-get _ k texts) _ ((NHit _ _ _ j _) (values (Some _ j) texts)) ((NMiss _ _ _ _) (values (None _) $ nm-set _ k i texts))))))
  (let ((many (HeapSrc) src) (many (IdMap $ Unit) marked) (many (Nat) next))
    (match many old _
      ((Some _ j) (values (SrcAt j) reached i))
      ((None _) (match many (heap-role _ blk) _
        ((RoleData) (values (SrcAt i) reached (Succ i)))
        ((RoleImm n) (values (SrcImm n) reached i))
        ((RoleDef) (values (SrcAt i) (refs-mark _ (block-refs _ blk) reached) (Succ i)))))))
  (let ((many (IdMap $ Named) heads2)) $ match many (block-head _ blk env) _ ((HDyn) heads) (else h (idmap-set _ pos (NmKnown (addr-rope _ at2) h) heads)))
  (tail $ heap-index _ hp rest next env texts2 (idmap-set _ pos src index) marked heads2))

(def-fns _ $ (many merged-at : (many (Nat) k) (many (Nat) i) (many (IdMap $ HeapSrc) index) -> (many (Maybe $ Nat) r))
  (let-match many (idmap-get _ k index) (Hit _ _ _ src _) ((Miss _ _ _ _) (None _)))
  (let-match many src (SrcAt j) (else (None _)))
  (match many (nat-lt j i) _ ((BTrue) (Some _ j)) ((BFalse) (None _))))

(def-fns _ $ (many heap-alias : (many (Bool) seen) (many (Rope) name) (many (Rope) ir) (many (Rope) aliases) -> (many (Rope) r))
  (match many seen _ ((BTrue) (rcat aliases $ rcat5 (RStr "let ") name (RStr " : Obj.t = heap.(") ir $ RStr ")\n")) ((BFalse) aliases)))

(def-fns _ $ (many field-stores : (erased (Hist Block) a) (subterm many (List $ Ref Block a) fields) (many (Rope) dest) (many (Nat) code) (many (Nat) step)
    (many (IdMap $ HeapSrc) index) (many (Rope) acc) -> (many (Rope) r))
  (let-match many fields (Cons _ f rest) ((Nil _) acc))
  (let ((many (Nat) twice)) $ nat-add code code)
  (let ((many (Nat) tagged) (many (Nat) src))
    (match many (idmap-get _ (ref-pos Block _ f) index) _
      ((Hit _ _ _ v _) (match many v _ ((SrcAt j) (values twice (Succ j))) ((SrcImm n) (values (Succ twice) n))))
      ((Miss _ _ _ _) (values twice (Zero)))))
  (tail $ field-stores _ rest dest (nat-add code step) step index $ rcat5 acc dest (RStr " ") (nat-rope tagged) $ rcat3 (RStr " ") (nat-rope src) $ RStr " "))

(def-fns _ $ (many heap-emit : (erased (Hist Block) hs) (many (Store Block hs) hp) (subterm many (List $ Ref Block hs) order) (many (Nat) i)
    (many (Env) env) (many (Decls) d) (many (IdMap $ HeapSrc) index) (many (IdMap $ Unit) reached) (many (IdMap $ Named) heads)
    (many (NameMap $ Nat) kinds) (many (Nat) nk) (many (Rope) kinds-r) (many (Rope) allocs) (many (Rope) texts) (many (Rope) aliases) (many (Rope) defs) (many (List $ Rope) fills) (many (Rope) stores)
    -> (many (Rope) kinds-r2) (many (Rope) allocs2) (many (Rope) texts2) (many (Rope) aliases2) (many (Rope) defs2) (many (List $ Rope) fills2) (many (Rope) stores2))
  (let-match many order (Cons _ at2 rest) ((Nil _) (values kinds-r allocs texts aliases defs (list-rev _ fills) stores)))
  (let ((erased _) (many blk) (erased _)) $ store-read Block hs hp at2)
  (let ((many name) (many ir)) (values (addr-rope _ at2) (nat-rope i)))
  (let ((many (Bool) seen)) $ idmap-mem _ (ref-pos Block _ at2) reached)
  (let-match many (merged-at (ref-pos Block _ at2) i index) (None _)
    ((Some _ j) (tail $ heap-emit _ hp rest i env d index reached heads kinds nk kinds-r allocs texts (heap-alias seen name (nat-rope j) aliases) defs fills stores)))
  (let ((many role)) $ heap-role _ blk)
  (let-match many (match many role (((Bool) _)) ((RoleImm _) (BTrue)) (else (BFalse))) (BFalse)
    ((BTrue) (tail $ heap-emit _ hp rest i env d index reached heads kinds nk kinds-r allocs texts aliases (match many seen (((Rope) _)) ((BTrue) (rcat defs $ block-let _ at2 _ blk env heads d)) ((BFalse) defs)) fills stores)))
  (let ((many (HeapKind) kind) (many (Rope) stored))
    (match many blk _
      ((BTag _ c fields)
        (let ((many (Nat) code)) $ match many (ctor-tagged c) _ ((BTrue) (match many (shape-wide $ ctor-shape c) _ ((BTrue) 2) ((BFalse) 1))) ((BFalse) 1))
        (values (KindThunk $ rope-str $ plain-build d c $ blank-words (list-length _ fields) $ Nil _) (field-stores _ fields ir code 1 index stores)))
      ((BArray _ n es) (values (KindSized 0 n) (field-stores _ (idmap-prefix _ es n $ Nil _) ir 1 1 index stores)))
      ((BTup _ fields) (values (KindSized 0 $ list-length _ fields) (field-stores _ fields ir 1 1 index stores)))
      ((BSlots _ n ks _) (values (KindThunk "to_any (Ffi_core.slots_new ())") (field-stores _ (idmap-prefix _ ks n $ Nil _) ir 0 0 index stores)))
      (else (values (match many (heap-text _ blk) _ ((Some _ k) k) ((None _) (KindThunk "to_any ()"))) stores))))
  (let ((many (NameMap $ Nat) kinds2) (many (Nat) nk2) (many (Rope) kinds-r3) (many (Rope) token) (many (Rope) texts3))
    (match many kind _
      ((KindSized code n) (values kinds nk kinds-r (rcat3 (nat-rope code) (RStr " ") (nat-rope n)) texts))
      ((KindText code s)
        (let ((many n) (erased _)) (str-length s))
        (values kinds nk kinds-r (rcat3 (nat-rope code) (RStr " ") (nat-rope n)) (rcat texts $ RStr s)))
      ((KindThunk e)
        (match many (nm-get _ e kinds) _
          ((NHit _ _ _ k _) (values kinds nk kinds-r (nat-rope $ nat-add k 4) texts))
          ((NMiss _ _ _ _) (values (nm-set _ e nk kinds) (Succ nk) (rcat kinds-r $ RStr $ str-cat3 "(fun () -> " e "); ") (nat-rope $ nat-add nk 4) texts))))))
  (let ((many (Rope) aliases3) (many (Rope) defs3) (many (List $ Rope) fills3))
    (match many role _
      ((RoleDef)
        (let ((many (List $ Rope) copied)) $ match many blk _ ((BGroup _ _ _ _ _) fills) (else (Cons _ (rcat4 (RStr "heap.(") ir (RStr ") <- ") name) fills)))
        (values aliases (rcat defs $ block-let _ at2 _ blk env heads d) copied))
      (else (values (heap-alias seen name ir aliases) defs fills))))
  (tail $ heap-emit _ hp rest (Succ i) env d index reached heads kinds2 nk2 kinds-r3 (rcat3 allocs token $ RStr " ") texts3 aliases3 defs3 fills3 stored))

; ---- The driver (lib/driver_core.ml): its operations on the prelude's values, each a direct build or match



(def-fns _ $ (many driver-make : (many (Decls) d) (many (Env) env) (many (String) name) -> (many (Rope) r))
  (let-match many (prelude-ctor env name) (Some _ c) ((None _) (RStr "(absurd ())")))
  (let ((many fs)) $ field-names (ctor-arity c) 0)
  (match many fs _
    ((Nil _) (build-rope d 0 c fs))
    ((Cons _ _ _) (lambda-rope fs $ build-rope d 0 c fs))))

(def-fns _ $ (many driver-un : (many (Decls) d) (many (Env) env) (many (String) tname) (many (ArmKind) k) -> (many (Rope) r))
  (match many (prelude-adt env tname) _
    ((None _) (RStr "(absurd ())"))
    ((Some _ adt) (lambda-rope (Cons _ (RStr "v") $ Nil _) $ dispatch-rope d 0 adt (all-live adt) (RStr "v") (ctor-arms d (adt-ctors adt) k $ Nil _) $ None _))))

(def-fns _ $ (many driver-op : (many (String) field) (many (Rope) r) -> (many (Rope) r2))
  (rcat3 (RStr $ str-cat3 "Driver_core." field " = ") r $ RStr "; "))

(def-fns _ $ (many driver-rope-of : (many (Decls) d) (many (Env) env) -> (many (Rope) r))
  (rcat5 (RStr "let driver = Driver_core.make ~str_of_host:(fun s -> to_any ((s, 0, String.length s) : Ffi_core.slice)) ~str_to_slice:(fun v -> (of_any v : Ffi_core.slice)) ~nat_to_z:(fun v -> (of_any v : Z.t)) ~nat_of_z:to_any { ")
    (rcat5 (driver-op "zero" $ driver-make d env "Zero") (driver-op "succ" $ driver-make d env "Succ") (driver-op "pred" $ driver-un d env "Nat" $ AkOption "Succ")
      (driver-op "u8" $ driver-make d env "MkU8") $ driver-op "un_u8" $ driver-un d env "U8" $ AkField)
    (rcat5 (driver-op "char" $ driver-make d env "MkChar") (driver-op "un_char" $ driver-un d env "Char" $ AkField) (driver-op "snil" $ driver-make d env "SNil")
      (driver-op "scons" $ driver-make d env "SCons") $ rcat (driver-op "un_str" $ driver-un d env "String" $ AkOption "SCons") $ rcat3 (driver-op "un_list" $ driver-un d env "List" $ AkOption "Cons") (driver-op "un_pair" $ driver-un d env "Pair" $ AkTuple) $ driver-op "un_some" $ driver-un d env "Maybe" $ AkOption "Some")
    (rcat5 (driver-op "some" $ driver-make d env "Some") (driver-op "none" $ driver-make d env "None") (driver-op "ok" $ driver-make d env "Ok")
      (driver-op "fail" $ driver-make d env "Fail") $ driver-op "unit" $ driver-make d env "MkUnit")
    (rcat5 (driver-op "cons" $ driver-make d env "Cons") (driver-op "nil" $ driver-make d env "Nil")
      (rcat5 (driver-op "pair" $ driver-make d env "MkPair") (driver-op "is_file" $ driver-make d env "IsFile")
        (driver-op "is_dir" $ driver-make d env "IsDir") (driver-op "is_other" $ driver-make d env "IsOther")
        $ driver-op "missing" $ driver-make d env "Missing")
      (rcat4 (driver-op "changed" $ driver-make d env "Changed") (driver-op "unchanged" $ driver-make d env "Unchanged")
        (rcat (driver-op "mk_usage" $ rcat3 (RStr "(to_any ") (driver-make d env "MkUsage") $ RStr ")") $ rcat3 (driver-op "mk_exited" $ rcat3 (RStr "(to_any ") (driver-make d env "MkExited") $ RStr ")")
          (driver-op "un_job" $ driver-un d env "ExecJob" $ AkTuple) $ driver-op "exec_results" $ driver-make d env "MkExecResults")
        $ rcat3 (driver-op "request" $ driver-un d env "Request" $ AkVariant) (driver-op "step" $ driver-un d env "Program" $ AkVariant)
        $ driver-op "is_start" $ driver-un d env "Stopwatch" $ AkIs "Start")
      $ RStr "Driver_core.apply = (fun (k : Obj.t) xs -> if xs = [] then (of_any k : unit -> Obj.t) () else List.fold_left (fun f (x : Obj.t) -> (of_any f : Obj.t -> Obj.t) x) k xs) }\n")))

(def-fns _ $ (many driver-rope : (many (Decls) d) (many (Env) env) (many (List $ String) reads) (many (List $ String) writes) (many (Maybe $ String) bytes) (many (Bool) with-env) (many (Bool) with-exec) -> (many (Rope) r))
  (match many (prelude-ctor env "Exit") _
    ((None _) (REmpty))
    ((Some _ _) (rcat5 (driver-rope-of d env) (RStr "let world = Driver_core.start ") (rcat3 (bracketed $ quoted-all reads $ Nil _) (RStr " ") (bracketed $ quoted-all writes $ Nil _))
      (match many bytes _ ((None _) (RStr " None")) ((Some _ b) (rcat3 (RStr " (Some ") (quoted b) $ RStr ")")))
      $ RStr $ str-cat3 " " (bool-ml with-env) $ str-cat3 " " (bool-ml with-exec) " world\nlet print_final = Driver_core.print world\n"))))

; ---- A printer per type for a final function's result (lib/extract.ml's show): each constructor's return
; type is unified with the type to find its many fields' types, as entering a branch does.

(def-adts $ (ShowMemo : -> Type)
  enum
  (many MkShowMemo : (many (Nat) fresh) (many (Nat) count) (many (List $ Pair (Term) $ String) known) (many (List $ Rope) defs) (many (Decls) decls) (many (Bool) refined) -> (ShowMemo)))

(def-fns _ $ (many memo-set-decls : (many (ShowMemo) memo) (many (Decls) d) -> (many (ShowMemo) r))
  (match many memo _ ((MkShowMemo fresh count known defs _ rf) (MkShowMemo fresh count known defs d rf))))

(def-fns _ $ (many memo-decls : (many (ShowMemo) memo) -> (many (Decls) d))
  (match many memo _ ((MkShowMemo _ _ _ _ d _) d)))

(def-fns _ $ (many memo-match : (many (ShowMemo) memo) (many (Adt) adt) -> (many (ShowMemo) r))
  (memo-set-decls memo $ collect-match adt (all-live adt) $ memo-decls memo))

(def-fns _ $ (many memo-decl-const : (many (ShowMemo) memo) (many (Nat) y) -> (many (ShowMemo) r))
  (memo-set-decls memo $ decl-const (memo-decls memo) y))

(def-fns _ $ (many memo-refined : (many (ShowMemo) memo) -> (many (Bool) r))
  (match many memo _ ((MkShowMemo _ _ _ _ _ rf) rf)))

(def-fns _ $ (many memo-refine : (many (ShowMemo) memo) -> (many (ShowMemo) r))
  (match many memo _ ((MkShowMemo fresh count known defs d _) (MkShowMemo fresh count known defs d $ BTrue))))

(def-fns _ $ (many memo-take-defs : (many (ShowMemo) memo) -> (many (ShowMemo) r) (many (List $ Rope) defs))
  (match many memo _ ((MkShowMemo fresh count known defs d rf) (values (MkShowMemo fresh count known (Nil _) d rf) defs))))

(def-fns _ $ (many memo-find : (subterm many (List $ Pair (Term) $ String) known) (many (Env) env) (many (Term) ty) -> (many (Maybe $ String) r))
  (let-match many known (Cons _ p rest) ((Nil _) (None _)))
  (let-match many p (MkPair _ _ t name))
  (match many (term-eq t ty) _
    ((BTrue) (Some _ name))
    ((BFalse) (tail $ memo-find rest env ty))))

(def-fns _ $ (many spaced : (subterm many (List $ Rope) parts) (many (Rope) acc) -> (many (Rope) r))
  (let-match many parts (Cons _ p rest) ((Nil _) (rcat acc $ RStr "\"\"")))
  (match many rest _
    ((Nil _) (rcat acc p))
    ((Cons _ _ _) (tail $ spaced rest $ rcat3 acc p $ RStr " ^ \" \" ^ "))))

; A literal type's printer, which prints the literal its value reads back from: the emitted OCaml spells it
; through Ffi_core (lib/extract.ml's literal_show). slc always compiles against the FFI, so a Nat is its
; integer and a String its slice; a Char and a U8 are their Nat (section 33), unwrapped by neither.
(def-fns _ $ (many lit-show : (many (Env) env) (many (Term) ty) -> (many (Maybe $ Rope) r))
  (let-match many (prelude-nullary env ty "Slot") (BFalse) ((BTrue) (Some _ $ RStr "\"_\"")))
  (let-match many (prelude-nullary env ty "Nat") (BFalse) ((BTrue) (Some _ $ RStr "(Z.to_string (of_any v : Z.t))")))
  (let-match many (prelude-nullary env ty "Char") (BFalse)
    ((BTrue) (Some _ $ RStr "(Ffi_core.lit_char (Z.to_int (of_any v : Z.t)))")))
  (match many (prelude-nullary env ty "String") (((Maybe $ Rope) _))
    ((BTrue) (Some _ $ RStr "(let (s, o, l) = (of_any v : Ffi_core.slice) in Ffi_core.lit_string (String.sub s o l))"))
    ((BFalse) (None $ Rope))))

(def-fns _ $ (many block-word : (many (Env) env) (many (Maybe $ Term) place) (many (Nat) i) (many (List $ Rope) words) (many (ShowMemo) memo) -> (many (Rope) w) (many (Nat) i2) (many (ShowMemo) memo2))
  (let-match many place (Some _ p) ((None _) (values (RCat (RStr "f") $ nat-rope i) (Succ i) memo)))
  (let ((many (Rope) constant) (many (ShowMemo) memoc)) $ match many (at-constant (env-words env) env p) _ ((Some _ y) (values (const-rope env y) $ memo-decl-const memo y)) ((None _) (values (RStr "(to_any ())") memo)))
  (let-match many p (TSlotOf c) (else (values constant i memoc)))
  (let-match many c (TBound k) (else (values constant i memoc)))
  (match many (list-nth _ words k) _ ((NthHit _ _ _ w _) (values w i memo)) ((NthMiss _ _ _ _) (values (RStr "(to_any ())") i memo))))

(let ((many show-hole)) "(Ffi_core.Leaf \"_\")")

(def-fns _ $ (many hole-of : (subterm many (List $ Pair (Nat) $ Maybe $ String) holes) (many (Nat) x) -> (many (Maybe $ Maybe $ String) r))
  (let-match many holes (Cons _ p rest) ((Nil _) (None _)))
  (let-match many p (MkPair _ _ h pr))
  (match many (nat-eqb h x) _ ((BTrue) (Some _ pr)) ((BFalse) (tail $ hole-of rest x))))

(def-fns _ $ (many hole-printer : (many (List $ Pair (Nat) $ Maybe $ String) holes) (many (Term) ty) -> (many (Maybe $ String) r))
  (let-match many ty (TVar x) (else (None _)))
  (match many (hole-of holes x) _ ((Some _ pr) pr) ((None _) (None _))))

(def-fns _ $ (many holes-in : (many (List $ Pair (Nat) $ Maybe $ String) holes) (subterm many (List $ Nat) xs) (many (List $ Nat) acc) -> (many (List $ Nat) hs))
  (let-match many xs (Cons _ x rest) ((Nil _) (list-rev _ acc)))
  (match many (and (is-some _ $ hole-of holes x) $ not $ list-mem-bin acc x) _
    ((BTrue) (tail $ holes-in holes rest $ Cons _ x acc))
    ((BFalse) (tail $ holes-in holes rest acc))))

(def-fns _ $ (many hole-printers : (many (List $ Pair (Nat) $ Maybe $ String) holes) (subterm many (List $ Nat) hs) (many (List $ String) acc) -> (many (List $ String) r))
  (let-match many hs (Cons _ h rest) ((Nil _) (list-rev _ acc)))
  (tail $ hole-printers holes rest $ match many (hole-printer holes $ TVar h) (((List $ String) _)) ((Some _ p) (Cons _ p acc)) ((None _) acc)))

(def-fns _ $ (many is-type-var : (many (Env) env) (many (Nat) x) -> (many (Bool) r))
  (term-eq (canon-env env $ type-of env x) type-term))

(def-fns _ $ (many hole-params : (many (Env) env) (subterm many (List $ Nat) hs) (many (Nat) i) (many (List $ Pair (Nat) $ Maybe $ String) acc) -> (many (List $ Pair (Nat) $ Maybe $ String) r) (many (Nat) n))
  (let-match many hs (Cons _ h rest) ((Nil _) (values (list-rev _ acc) i)))
  (let ((many (Maybe $ String) p) (many (Nat) i2)) $ match many (is-type-var env h) _ ((BTrue) (values (Some _ $ str-cat "p" $ nat-str i) (Succ i))) ((BFalse) (values (None _) i)))
  (tail $ hole-params env rest i2 $ Cons _ (MkPair _ _ h p) acc))

(def-fns _ $ (many param-decls : (subterm many (Nat) n) (many (String) acc) -> (many (String) r))
  (match many n _ ((Zero) acc) ((Succ k) (tail $ param-decls k $ str-cat (str-cat3 "(p" (nat-str k) " : Obj.t -> Ffi_core.shown) ") acc))))

(def-fns _ $ (many applied : (many (String) name) (many (List $ String) ps) -> (many (String) r))
  (match many ps _ ((Nil _) name) ((Cons _ _ _) (str-cat3 "(" (join-strs (Cons _ name ps) " ") ")"))))

(def-fns _ $ (many hole-moved : (many (Env) env) (subterm many (List $ Nat) hs) -> (many (Bool) r))
  (let-match many hs (Cons _ h rest) ((Nil _) (BFalse)))
  (or (not $ term-eq (canon-env env $ TVar h) $ TVar h) $ tail $ hole-moved env rest))

(def-fns _ $ (many same-head : (many (Term) a) (many (Term) b) -> (many (Bool) r))
  (let-match many a (TApp ha _) (else (BFalse)))
  (let-match many b (TApp hb _) (else (BFalse)))
  (let-match many ha (TVar x) (else (BFalse)))
  (let-match many hb (TVar y) (else (BFalse)))
  (nat-eqb x y))

(def-fns _ $ (many grown : (subterm many (List $ Pair (Term) (Nat)) stack) (many (Term) key) (many (Nat) n) -> (many (Bool) r))
  (let-match many stack (Cons _ p rest) ((Nil _) (BFalse)))
  (let-match many p (MkPair _ _ k m))
  (match many (and (same-head k key) $ nat-lt m n) _ ((BTrue) (BTrue)) ((BFalse) (tail $ grown rest key n))))

(def-fns _ $ (many var-count : (many (Term) t) -> (many (Nat) n))
  (list-length _ $ term-vars t $ Nil _))

(def-fns _ $ (many show-key : (many (ShowMemo) memo) (many (List $ Nat) hs) (many (Term) ty) -> (many (Term) key))
  (match many memo _ ((MkShowMemo fresh _ _ _ _ _) (mapv (abstract hs ty) (OpWild fresh) 0))))

(def-fns _ $ (many memo-lookup : (many (ShowMemo) memo) (many (Env) env) (many (Term) key) -> (many (Maybe $ String) r))
  (match many memo _ ((MkShowMemo _ _ known _ _ _) (memo-find known env key))))

(def-fns _ $ (many show-args-done : (many (ShowMemo) memo) (many (String) name) (many (List $ String) acc) -> (many (ShowMemo) memo2) (many (Maybe $ String) r))
  (values memo $ Some _ $ applied name $ list-rev _ acc))

(def-fns _
  ((many show-type : (subterm many (Nat) fuel) (many (Env) env) (many (List $ Pair (Nat) $ Maybe $ String) holes) (many (List $ Pair (Term) (Nat)) stack) (many (Term) ty0) (many (ShowMemo) memo) -> (many (ShowMemo) memo2) (many (String) name))
    (let-match many fuel (Succ k) ((Zero) (values memo "show_any")))
    (let-match many (memo-refined memo) (BFalse) ((BTrue) (values memo "show_any")))
    (let ((many ty)) $ canon-env env ty0)
    (let-match many (hole-printer holes ty) (None _) ((Some _ p) (values memo p)))
    (let ((many hs)) $ holes-in holes (term-vars ty $ Nil _) (Nil _))
    (let ((many printers)) $ hole-printers holes hs $ Nil _)
    (let ((many key)) $ show-key memo hs ty)
    (let-match many (memo-lookup memo env key) (None _) ((Some _ name) (values memo $ applied name printers)))
    (let ((many n)) $ var-count ty)
    (let ((many memo2) (many general)) $ match many (grown stack key n) (((ShowMemo) _) ((Maybe $ String) _))
      ((BTrue) (notail $ show-general k env holes stack ty memo))
      ((BFalse) (values memo $ None _)))
    (let-match many general (None _) ((Some _ e) (values memo2 e)))
    (tail $ show-generate k env hs key n stack ty memo2 printers))

  ((many show-general : (subterm many (Nat) fuel) (many (Env) env) (many (List $ Pair (Nat) $ Maybe $ String) holes) (many (List $ Pair (Term) (Nat)) stack) (many (Term) ty) (many (ShowMemo) memo) -> (many (ShowMemo) memo2) (many (Maybe $ String) r))
    (let-match many fuel (Succ k) ((Zero) (values memo $ None _)))
    (let-match many ty (TApp h args) (else (values memo $ None _)))
    (let-match many h (TVar t) (else (values memo $ None _)))
    (let-match many (canon-env env $ type-of env t) (TTyCtor ps) (else (values memo $ None _)))
    (let ((many env2) (many fids) (erased _)) $ open-tele ps env (None _) (None _) (None _) (Nil _) $ BFalse)
    (let ((many pattern)) $ TApp h $ list-rev _ $ tvars-rev fids $ Nil _)
    (let ((many key)) $ show-key memo fids pattern)
    (let ((many (ShowMemo) memo1) (many (String) name)) $ match many (memo-lookup memo env key) _
      ((Some _ name) (values memo name))
      ((None _) (notail $ show-generate k env2 fids key (var-count pattern) stack pattern memo $ Nil _)))
    (let-match many (memo-refined memo1) (BFalse) ((BTrue) (values memo $ None _)))
    (tail $ show-args k env holes stack env2 fids args memo1 name $ Nil _))

  ((many show-args : (subterm many (Nat) fuel) (many (Env) env) (many (List $ Pair (Nat) $ Maybe $ String) holes) (many (List $ Pair (Term) (Nat)) stack) (many (Env) envh) (many (List $ Nat) fids) (many (List $ Term) args) (many (ShowMemo) memo)
      (many (String) name) (many (List $ String) acc) -> (many (ShowMemo) memo2) (many (Maybe $ String) r))
    (let-match many fuel (Succ k) ((Zero) (show-args-done memo name acc)))
    (let-match many fids (Cons _ x rest) ((Nil _) (show-args-done memo name acc)))
    (let-match many args (Cons _ a more) ((Nil _) (show-args-done memo name acc)))
    (let ((many (ShowMemo) memo1) (many (List $ String) acc1)) $ match many (is-type-var envh x) _
      ((BTrue) (let ((many m1) (many e)) $ notail $ show-type k env holes stack a memo) (values m1 $ Cons _ e acc))
      ((BFalse) (values memo acc)))
    (tail $ show-args k env holes stack envh rest more memo1 name acc1))

  ((many show-generate : (subterm many (Nat) fuel) (many (Env) env) (many (List $ Nat) hs) (many (Term) key) (many (Nat) n) (many (List $ Pair (Term) (Nat)) stack0) (many (Term) ty) (many (ShowMemo) memo)
      (many (List $ String) printers) -> (many (ShowMemo) memo2) (many (String) name))
    (let-match many fuel (Succ k) ((Zero) (values memo $ applied "show_any" printers)))
    (let-match many memo (MkShowMemo fresh count known defs ds rf))
    (let ((many holes) (many np)) $ hole-params env hs 0 $ Nil _)
    (let ((many stack)) $ Cons _ (MkPair _ _ key n) stack0)
    (let ((many name)) $ str-cat "show_" $ nat-str count)
    (let ((many memo1)) $ MkShowMemo fresh (Succ count) (Cons _ (MkPair _ _ key name) known) defs ds rf)
    (let ((many (ShowMemo) memo2) (many (Rope) body))
      (match many (lit-show env ty) (((ShowMemo) _) ((Rope) r0))
        ((Some _ text) (values memo1 $ rwrap "(Ffi_core.Leaf " text ")"))
        ((None _)
          (let-match many ty (TApp _ _)
            ((TFn _ _ _ _) (values memo1 $ RStr show-hole))
            ((TCell _ _) (values memo1 $ RStr show-hole))
            ((TValCtor _ _) (values memo1 $ RStr show-hole)) (else (values memo1 $ RStr show-hole)))
          (let-match many (type-adt env ty) (Some _ adt)
            ((None _) (values memo1 $ RStr show-hole)))
          ; the tag where there is one, else the sole non-phantom constructor; a union with
          ; several has no way to choose and prints `_` (section 45)
          (let ((many usable))
            (match many (adt-tagged adt) (((List $ Ctor) _))
              ((BTrue) (adt-ctors adt))
              ((BFalse) (match many (lone-ctor adt) (((List $ Ctor) _))
                          ((None _) (Nil _))
                          ((Some _ c) (Cons _ c $ Nil _))))))
          (let ((many memo3) (many arms)) $ notail $ show-arms k env holes hs stack ty usable (memo-match memo1 adt) (adt-tagged adt) $ Nil _)
          (match many arms (((ShowMemo) _) ((Rope) r2))
            ((Nil _) (values memo3 $ RStr show-hole))
            ((Cons _ _ _)
              (values memo3 $ dispatch-rope (memo-decls memo3) 0 adt (all-live adt) (RStr "v") arms $ Some _ $ RStr show-hole))))))
    (match many memo2 _
      ((MkShowMemo fresh2 count2 known2 defs2 ds2 rf2)
        (values (MkShowMemo fresh2 count2 known2 (Cons _ (rcat4 (RStr name) (RStr $ str-cat " " $ param-decls np "") (RStr "(v : Obj.t) : Ffi_core.shown = ") body) defs2) ds2 rf2) $ applied name printers))))

  ; One arm per non-phantom constructor whose return type the instance does not refute, the opened objects
  ; merged as entering a branch does, its fields shown only then, as the reference's exception skips them.
  ((many show-arms : (subterm many (Nat) fuel) (many (Env) env) (many (List $ Pair (Nat) $ Maybe $ String) holes) (many (List $ Nat) hs) (many (List $ Pair (Term) (Nat)) stack) (many (Term) ty) (many (List $ Ctor) ctors) (many (ShowMemo) memo) (many (Bool) tagged)
      (many (List $ Arm) acc) -> (many (ShowMemo) memo2) (many (List $ Arm) arms))
    (let-match many fuel (Succ k) ((Zero) (values memo $ list-rev _ acc)))
    (let-match many ctors (Cons _ c rest) ((Nil _) (values memo $ list-rev _ acc)))
    (let-match many c (MkCtor cname cid index arity _ _ _ _))
    (let ((many ctele) (many ret)) $ ctor-type env $ listed-entry env ty cid)
    (let ((many envb) (many fids) (erased _)) $ open-tele ctele env (None _) (None _) (None _) (Nil _) $ BFalse)
    (let ((many (Env) envb2) (many (Bool) live))
      (match many (merge-all $ unify-force (Forcing envb) (instantiate (tvars-rev fids $ Nil _) ret) ty) _
        ((UOk e2) (values e2 $ BTrue))
        ((UContra _) (values envb $ BFalse))))
    (let ((many memo1)) $ match many (and live $ hole-moved envb2 hs) (((ShowMemo) _)) ((BTrue) (memo-refine memo)) ((BFalse) memo))
    (let ((many (ShowMemo) memo2) (many (List $ Rope) shown))
      (match many live _
        ((BTrue) (notail $ show-block-fields k envb2 holes stack ctele fids memo1 0 (Nil _) $ Nil _))
        ((BFalse) (values memo1 $ Nil _))))
    ; Ffi_core.render is the one definition the interpreter, an extracted program and this
    ; output share, so `$` is not decided again here (section 45)
    (let ((many (Rope) text))
      (rcat4 (RStr "(Ffi_core.Node (") (quoted cname) (rwrap ", [ " (rjoin shown "; ") " ]))") $ REmpty))
    (tail $ show-arms k env holes hs stack ty rest memo2 tagged $ match many live (((List $ Arm) _)) ((BTrue) (Cons _ (MkArm index (field-names arity 0) text) acc)) ((BFalse) acc)))

  ((many show-block-fields : (subterm many (Nat) fuel) (many (Env) env) (many (List $ Pair (Nat) $ Maybe $ String) holes) (many (List $ Pair (Term) (Nat)) stack) (many (List $ Entry) tele) (many (List $ Nat) fids) (many (ShowMemo) memo) (many (Nat) i) (many (List $ Rope) words)
      (many (List $ Rope) acc) -> (many (ShowMemo) memo2) (many (List $ Rope) shown))
    (let-match many fuel (Succ k) ((Zero) (values memo $ list-rev _ acc)))
    (let-match many fids (Cons _ x rest) ((Nil _) (values memo $ list-rev _ acc)))
    (let ((many (Maybe $ Term) place) (many (List $ Entry) trest)) $ match many tele _ ((Nil _) (values (None _) $ Nil _)) ((Cons _ e er) (values (entry-place e) er)))
    (match many (entry-mult-of env x) (((ShowMemo) _) ((List $ Rope) rs))
      ((Erased)
        (tail $ show-block-fields k env holes stack trest rest memo i (Cons _ (RStr "(to_any ())") words) $ Cons _ (RStr "(fun () -> Ffi_core.Leaf \"_\")") acc))
      (else
        (let ((many memo2) (many name)) $ notail $ show-type k env holes stack (type-of env x) memo)
        (let ((many fw) (many i2) (many memo2b)) $ block-word env place i words memo2)
        (tail $ show-block-fields k env holes stack trest rest memo2b i2 (Cons _ fw words) $ Cons _ (rcat5 (RStr "(fun () -> ") (RStr name) (RStr " ") fw $ RStr ")") acc)))))

(def-fns _ $ (many show-defs : (many (List $ Rope) defs) -> (many (Rope) r))
  (match many defs _
    ((Nil _) (REmpty))
    ((Cons _ _ _) (rcat3 (RStr "let rec ") (rjoin (list-rev _ defs) "\nand ") $ RStr "\n"))))

; A final that is a constructor prints `_`, as the reference does (section 45).
(def-fns _ $ (many named-final : (erased (Hist Block) hs) (many (Store Block hs) hp) (many (Ref Block hs) v) -> (many (Maybe $ String) r))
  (let ((erased _) (many b) (erased _)) $ store-read Block hs hp v)
  (let-match many b (BCtorFn _ _) (else (None $ String)))
  (Some _ "_"))

(def-fns _ $ (many show-final : (many (Env) env) (many (Term) ty) (many (Rope) arg) (many (ShowMemo) memo) -> (many (ShowMemo) memo2) (many (Rope) r))
  (let ((many memo1) (many name)) $ show-type show-fuel env (Nil _) (Nil _) ty memo)
  (let ((many memo2) (many defs)) $ memo-take-defs memo1)
  (values memo2 $ rcat5 (show-defs defs) (RStr "let () = print_final (Ffi_core.render (") (RStr name) arg $ RStr ")\n"))

(def-fns _ $ (many final-rope : (many (Env) env) (erased (Hist Block) hs) (many (Store Block hs) hp) (many (Ref Block hs) v) (many (Term) ty) (many (Maybe $ Adt) native) (many (Nat) idx) (many (ShowMemo) memo) -> (many (ShowMemo) memo2) (many (Rope) r))
  (let ((many vr)) $ addr-rope _ v)
  (let-match many native (None _)
    ((Some _ adt)
      (let ((many d1)) $ collect-match adt (all-live adt) $ memo-decls memo)
      (values (memo-set-decls memo d1) $ rcat4 (rcat3 (RStr "let () = if Sys.argv.(1) = \"") (RStr $ nat-str idx) $ RStr "\" then let v = (of_any ") vr (RStr " : unit -> Obj.t) () in ") $ rcat (dispatch-rope d1 0 adt (all-live adt) (RStr "v") (ctor-arms d1 (adt-ctors adt) (AkIndex) $ Nil _) $ None _) $ RStr "\n")))
  (let-match many (classify-final env ty) (FPlain)
    ((FMain) (values memo $ rcat3 (RStr "let () = driver.run_main world ") vr $ RStr "\n"))
    ((FProgram) (values memo $ rcat3 (RStr "let () = exit (driver.run_program world ") vr $ RStr ")\n"))
    ((FThunk t) (show-final env t (rcat3 (RStr " ((of_any ") vr $ RStr " : unit -> Obj.t) ()))") memo)))
  (let-match many (named-final _ hp v) (None _)
    ((Some _ text) (values memo $ rcat3 (RStr "let () = print_final ") (quoted text) $ RStr "\n")))
  (show-final env ty (rcat3 (RStr " ") vr $ RStr ")") memo))

(def-fns _ $ (many emit-finals : (erased (Hist Block) hs) (many (Store Block hs) hp) (subterm many (List $ Pair (Ref Block hs) $ Term) fs) (many (Env) env) (many (List $ Adt) natives) (many (Nat) idx) (many (ShowMemo) memo) (many (Rope) acc) -> (many (ShowMemo) memo2) (many (Rope) r))
  (let-match many fs (Cons _ p rest)
    ((Nil _) (values memo acc)))
  (let-match many p (MkPair _ _ v ty))
  (let ((many native) (many nrest)) $ match many natives (((Maybe $ Adt) _) ((List $ Adt) _)) ((Cons _ a more) (values (Some _ a) more)) ((Nil _) (values (None _) $ Nil _)))
  (let ((many memo1) (many r1)) $ final-rope env _ hp v ty native idx memo)
  (tail $ emit-finals _ hp rest env nrest (Succ idx) memo1 $ rcat acc r1))

(def-fns _ $ (many finals-decls : (erased (Hist Block) hs) (many (Store Block hs) hp) (many (List $ Pair (Ref Block hs) $ Term) fs) (many (Env) env) (many (List $ Adt) natives) (many (Decls) d) -> (many (Decls) d2) (many (Rope) r))
  (let ((many memo) (many r)) $ emit-finals _ hp fs env natives (Zero) (MkShowMemo (env-fresh-bound env) 0 (Nil _) (Nil _) d $ BFalse) $ REmpty)
  (values (memo-decls memo) r))

; The prelude's types the driver and any printer may name, declared whether or not the program reaches them.
(def-fns _ $ (many collect-prelude : (subterm many (List $ String) names) (many (Env) env) (many (Decls) d) -> (many (Decls) r))
  (match many names _
    ((Nil _) d)
    ((Cons _ n rest) (tail $ collect-prelude rest env $ match many (prelude-adt env n) (((Decls) _)) ((None _) d) ((Some _ adt) (collect-adt adt d))))))

(def-fns _ $ (many roots-of-finals : (erased (Hist Block) hs) (subterm many (List $ Pair (Ref Block hs) $ Term) fs)
    (many (Env) env) (many (IdMap $ EInfo hs) en) (many (List $ Ref Block hs) acc) -> (many (List $ Ref Block hs) r))
  (let-match many fs (Cons _ p rest)
    ((Nil _) acc))
  (match many p _ ((MkPair _ _ v _) (tail (roots-of-finals _ rest env en $ Cons _ v acc)))))

(def-fns _ $ (many emit-program : (many (Bool) templates) (many (List $ String) reads) (many (List $ String) writes) (many (Maybe $ String) bytes) (many (Bool) with-env) (many (Bool) with-exec) (many (Env) env) (many (List $ Adt) natives) -> (many (Rope) r))
  (let ((erased hs) (many hp) (many en) (many fi)) $ env-store env)
  (let ((many d0)) $ collect-prelude (Cons _ "Array" $ Cons _ "Nat" $ Cons _ "String" $ Cons _ "Program" $ Cons _ "Request" $ Cons _ "Stopwatch" $ Cons _ "Maybe" $ Cons _ "Result" $ Cons _ "List" $ Cons _ "Pair" $ Cons _ "EntryKind" $ Cons _ "Change" $ Cons _ "Unit" $ Cons _ "Usage" $ Cons _ "Exited" $ Cons _ "ExecJob" $ Cons _ "ExecResults" $ Nil _) env $ MkDecls (Nil _) (Nil _) (match many templates (((List $ Template) _)) ((BTrue) (parse-templates (split-on extern-templates #\newline) $ Nil _)) ((BFalse) (Nil _))) (Nil _))
  (let-match many hp (MkStore _ _ bound lb _))
  (let ((many d0b) (many _)) $ finals-decls _ hp (list-rev _ fi) env natives d0)
  (let ((many d0c) (many cids)) $ decl-take-consts d0b)
  (let ((many roots)) $ settled-refs _ en cids $ roots-of-finals _ fi env en (Nil _))
  (let ((many acc2) (many reached) (many d2))
    $ trace-loop _ bound lb hp (Zero) bound (AddZero bound) (MEmpty _) (BdEmpty _ bound) roots (Nil _) roots env en d0c)
  (def-fns REF-CMP $ (many ref-le : (many (Ref Block hs) x) (many (Ref Block hs) y) -> (many (Bool) b))
    (nat-lt (ref-pos Block _ x) (ref-pos Block _ y)))
  (let ((many order)) $ ref-sort (Ref Block hs) ref-le acc2)
  (let ((many index) (many marked) (many heads)) $ heap-index _ hp order 0 env (nm-empty _) (MEmpty _) (refs-mark _ reached $ MEmpty _) $ MEmpty _)
  (let ((many kinds) (many allocs) (many texts) (many aliases) (many defs) (many fills) (many stores))
    $ heap-emit _ hp order 0 env d2 index marked heads (nm-empty _) 0 (REmpty) (REmpty) (REmpty) (REmpty) (REmpty) (Nil _) (REmpty))
  (let ((many d3) (many finals)) $ finals-decls _ hp (list-rev _ fi) env natives d2)
  (rcat5 (RStr runtime-header) (decls-rope d3) (driver-rope d3 env reads writes bytes with-env with-exec)
    (rcat5 (rcat5 (RStr "let heap : Obj.t array = Ffi_core.heap_alloc [| ") kinds (RStr "|] ") (quoted $ rope-str texts) $ rcat3 (RStr " \"") allocs $ RStr "\"\n") aliases defs (fill-chunks fills 0 0 $ REmpty)
      $ rcat3 (RStr "let () = Ffi_core.heap_fill heap \"") stores $ RStr "\"\n")
    finals))
