(* Runs every tests/*.sl. Directives are comment lines, read wherever in the file they sit; one that names
   a line of the test itself is written at the end, so that adding it does not move the lines it names.
   "; needs: a b" runs tests/a.sl and tests/b.sl first in the same scope;
   "; expect: text" requires that printed line, "<**>" in it matching any run of characters; "; error: text" requires a failure mentioning text;
   "; stdin: text" lines, joined by newlines, are the input a program reads; "; args: a b" its arguments;
   "; env: NAME=value" a variable in its environment, which holds those alone;
   "; confine-read: path" and "; confine-write: path", one path each, what its file requests start confined to,
   as --confine-read and --confine-write give it;
   "; comptime-unconfine: name" a name `read-file` may read relative to, as --comptime-unconfine gives it;
   "; confine-output-bytes: n" the output it may write, as --confine-output-bytes gives it;
   "; no-env: yes" hides the environment from the program, as --no-env does;
   "; no-exec: yes" refuses it the Exec request, as --no-exec does;
   the test's own binders are checked as --warn-unused does, unless it says "; warn-unused: no";
   a needed file from outside tests/, such as ../std/nat, is checked as --warn-unused does whatever the test
   says, and fails the test if it warns at all, as the prelude, checked once before any test, fails the run;
   "; eval-fuel: n" bounds the evaluator as --eval-fuel does;
   "; host-path: yes" keeps the host's PATH where self/bootstrap.sh clears the environment, for a test whose
   compilation runs the host's tools;
   "; stderr: text" a line it must write to stderr; "; exit: n" the code a Program must exit with;
   "; warns: text" a line the file must warn with, elaborating it or checking its indentation, whether or not it goes on to be refused;
   "; externs: only" runs the test with the FFI alone, for one whose model is too slow to run, and
   "; externs: none" with the models alone;
   a test that reaches a `native-compute` runs again under --no-native, unless it says "; native: only";
   "; extract-bytes-at-most: n" bounds the size of the OCaml its extraction writes;
   "; prelude: none" runs it without lib/prelude.sl, for one that declares what it needs itself;
   "; bounded-stack: mode" runs it under --bounded-stack mode;
   "; goal: mode" runs it under --goal mode, extracting nothing when the mode is open or proved;
   "; flags: --f ..." gives it further command-line flags, which must be refused, a test naming one that only
   slc takes passing here. *)
open Sleight

let dir = "../tests"
let read = Program.read_file and write = Program.write_file

(* The path from the repository root, which is what bootstrap.sh hands slc, not the path read from here. *)
let label name = "tests/" ^ name ^ ".sl"

let directive src key =
  let prefix = "; " ^ key ^ ": " in
  let value line = if String.starts_with ~prefix line then Some (String.sub line (String.length prefix) (String.length line - String.length prefix)) else None in
  List.filter_map value (String.split_on_char '\n' src)

let preloaded = lazy (Elab.bounded_stack := `Error; Builtin.load ())
let ocamlfind = lazy (Sys.command "ocamlfind ocamlopt -version > /dev/null 2>&1" = 0)

let at s i p = i + String.length p <= String.length s && String.sub s i (String.length p) = p
let rec parts pat i j =
  if j >= String.length pat then [ String.sub pat i (j - i) ]
  else if at pat j "<**>" then String.sub pat i (j - i) :: parts pat (j + 4) (j + 4)
  else parts pat i (j + 1)
let glob pat line =
  let n = String.length line in
  let rec go i = function
    | [] -> i = n
    | p :: rest -> List.exists (fun j -> at line j p && go (j + String.length p) rest) (List.init (n - i + 1) (( + ) i))
  in
  match parts pat 0 0 with first :: rest -> at line 0 first && go (String.length first) rest | [] -> false
let globbed want got =
  let w = String.split_on_char '\n' want and g = String.split_on_char '\n' got in
  List.compare_lengths w g = 0 && List.for_all2 glob w g

let report out err code expect stderr exit =
  Printf.sprintf "printed:\n%sstderr:\n%sexit %d\nexpected:\n%sstderr:\n%sexit %d" out err code expect stderr exit

let split_env s = Option.map (fun i -> (String.sub s 0 i, String.sub s (i + 1) (String.length s - i - 1))) (String.index_opt s '=')

let extracted name externs templates source limit input args envs expect stderr exit =
  if not (Lazy.force ocamlfind) then Some "ocamlfind is not available to compile the extracted program"
  else
    let base = Filename.concat "extract" (name ^ if not externs then "_src" else if templates then "_ffi" else "_ffi_view") in
    (try Sys.mkdir "extract" 0o755 with Sys_error _ -> ());
    match source with
    | Error m -> Some ("extraction failed: " ^ m)
    | Ok text when List.exists (fun n -> String.length text > int_of_string n) limit ->
        Some (Printf.sprintf "extraction wrote %d bytes, more than %s" (String.length text) (String.concat ", " limit))
    | Ok text ->
        write (base ^ ".ml") text;
        ignore (Sys.command ("rm -rf " ^ Filename.quote (base ^ ".exe.build")));
        let built = Program.build true (base ^ ".exe") text in
        if built <> 0 then
          Some (Printf.sprintf "extracted program failed to build (exit %d), see the messages above and %s.ml" built base)
        else (
          write (base ^ ".in") input;
          let code =
            Sys.command
              (Printf.sprintf "env -i %s ./%s.exe %s < %s.in > %s.out 2> %s.err"
                 (String.concat " " (List.map (fun (n, v) -> Filename.quote (n ^ "=" ^ v)) envs))
                 base (String.concat " " (List.map Filename.quote args)) base base base)
          in
          let out = read (base ^ ".out") and err = read (base ^ ".err") in
          if globbed expect out && err = stderr && code = exit then None else Some ("extracted program " ^ report out err code expect stderr exit))

(* Every test runs with the FFI's implementations and again with them stripped (section 42's invariant). *)
let rec run_test name =
  let src = read (Filename.concat dir (name ^ ".sl")) in
  let flags = List.filter (String.starts_with ~prefix:"--") (List.concat_map (String.split_on_char ' ') (directive src "flags")) in
  if List.exists (fun f -> not (List.mem f (Program.valued @ Program.switches))) flags then None else
  let modes = [ (true, "with externs"); (false, "without externs") ] in
  let modes = match directive src "externs" with [ "only" ] -> [ List.hd modes ] | [ "none" ] -> List.tl modes | _ -> modes in
  let natives = if directive src "native" = [ "only" ] then [ (true, "") ] else [ (true, ""); (false, " under --no-native") ] in
  let run (externs, mode) (compiled, how) =
    if compiled then Elab.native_reached := false;
    if compiled || !Elab.native_reached then (
      Value.use_externs := externs;
      Elab.compiled_native := compiled;
      Option.map (fun m -> mode ^ how ^ ": " ^ m) (run_mode name externs src flags))
    else None
  in
  List.find_map (fun m -> List.find_map (run m) natives) modes

and run_mode name externs src flags =
  let needs = List.concat_map (String.split_on_char ' ') (directive src "needs") in
  let printed = Buffer.create 64 and errors = Buffer.create 64 and warnings = Buffer.create 64 and library = Buffer.create 64 and code = ref 0 in
  Env.warn := (fun s -> Buffer.add_string warnings s);
  let input = String.concat "\n" (directive src "stdin") in
  let lines = ref (if input = "" then [] else String.split_on_char '\n' input) in
  let read_line () = match !lines with [] -> None | l :: rest -> lines := rest; Some l in
  let read_rest () = let rest = String.concat "\n" !lines in lines := []; rest in
  let args = List.concat_map (String.split_on_char ' ') (directive src "args") in
  let envs = List.filter_map split_env (directive src "env") in
  Extract.with_env := directive src "no-env" = [];
  let visible = if !Extract.with_env then envs else [] in
  Extract.with_exec := directive src "no-exec" = [];
  let fence = ref Program.unconfined in
  Extract.reads := directive src "confine-read";
  Extract.writes := directive src "confine-write";
  Result.iter_error failwith (Program.restrict fence !Extract.reads !Extract.writes);
  let limit = ref None in
  Extract.output_bytes := None;
  Eval.fuel := Option.map int_of_string (List.nth_opt (directive src "eval-fuel") 0);
  List.iter (fun b -> limit := Result.fold ~ok:Fun.id ~error:failwith (Program.output_limit b); Extract.output_bytes := Some b) (directive src "confine-output-bytes");
  let world =
    { Program.read_rest; read_line; out = Buffer.add_substring printed; err = Buffer.add_substring errors; args;
      env = (fun n -> List.assoc_opt n visible); envs = (fun () -> visible); cwd = Sys.getcwd;
      exit = (fun n -> code := n); print = (fun s -> Buffer.add_string printed (s ^ "\n")); exec = !Extract.with_exec; fence; limit; used = ref 0 }
  in
  let consume = Program.consume world in
  (* The test's own final is run only after the extracted sources are taken: running it may update a unique
     Settled in place, which the extracted program must start from as elaboration left it, as --extract does. *)
  let final = ref None in
  let prelude = directive src "prelude" <> [ "none" ] in
  Elab.goal_mode := (match directive src "goal" with [ m ] -> List.assoc m Elab.goal_modes | _ -> Elab.Unrequired);
  Elab.goal := None;
  Elab.discharged := None;
  let goal = !Elab.goal_mode <> Elab.Unrequired in
  let outcome =
    try
      Option.iter (fun m -> raise (Env.Error (Reader.nowhere, m))) (Program.goal_refusal !Elab.goal_mode ((if prelude then [] else [ "--no-prelude" ]) @ flags));
      if flags <> [] then failwith "the flags of a `; flags:` directive were not refused";
      Elab.sources := List.map (fun n -> (label n, dir)) (name :: needs) @ List.map (fun n -> (n, Elab.source_dir n)) (directive src "comptime-unconfine");
      let one env n = List.fold_left (Elab.run_file ~consume) env (Reader.files (label n) (read (Filename.concat dir (n ^ ".sl")))) in
      let need env n =
        let outside = String.starts_with ~prefix:"../" n in
        Env.warn_unused := outside;
        Env.warn := (fun s -> Buffer.add_string (if outside then library else warnings) s);
        let mode = !Elab.bounded_stack in
        if String.starts_with ~prefix:"../std/" n then Elab.bounded_stack := `Error;
        Fun.protect ~finally:(fun () -> Elab.bounded_stack := mode; Env.warn := (fun s -> Buffer.add_string warnings s)) (fun () -> one env n)
      in
      Elab.bounded_stack := (match directive src "bounded-stack" with [ m ] -> List.assoc m Elab.bounded_stack_modes | _ -> `None);
      Env.warn_unused := false;
      let env = List.fold_left need (if externs && prelude && !Elab.compiled_native then Lazy.force preloaded else Builtin.load ~prelude ()) needs in
      Env.warn_unused := directive src "warn-unused" <> [ "no" ];
      Env.fn_same := directive src "fn-same" = [ "yes" ];
      Buffer.clear printed;
      Buffer.clear warnings;
      Env.trace := List.filter (function Env.Final _ -> false | _ -> true) !Env.trace;
      let files = Reader.files (label name) src in
      let held env ty v = final := Some (env, ty, v) in
      let env = List.fold_left (fun env (i, f) -> Elab.run_file ~consume:(if i = List.length files - 1 then held else consume) env f) env (List.mapi (fun i f -> (i, f)) files) in
      let source templates = Extract.templates := templates; (try Ok (Extract.emit env (List.rev !Env.trace)) with e -> Error (Printexc.to_string e)) in
      let sources = List.map (fun t -> (t, source t)) (if goal then [] else if externs then [ true; false ] else [ true ]) in
      Option.iter (fun (env, ty, v) -> consume env ty v) !final;
      Option.iter (fun r -> Buffer.add_string errors (r ^ "\n"); Buffer.add_string printed (Program.goal_verdict !Elab.goal_mode true ^ "\n")) (Elab.close_goal ());
      Ok (sources, Buffer.contents printed)
    with e -> (match Program.explain (label name) e with Some m -> Error m | None -> raise e)
  in
  let contains msg needle = List.exists (glob ("<**>" ^ needle ^ "<**>")) (String.split_on_char '\n' msg) in
  let lines key = String.concat "" (List.map (fun s -> s ^ "\n") (directive src key)) in
  let expect = lines "expect" and stderr = lines "stderr" in
  let exit = match directive src "exit" with [ n ] -> int_of_string n | _ -> 0 in
  let failures = directive src "error" in
  (* A warning is checked whichever way elaboration went, a refused program warning as readily as one that runs. *)
  let warned = Buffer.contents warnings in
  let mismatched_warnings =
    let got = String.split_on_char '\n' warned and want = String.split_on_char '\n' (lines "warns") in
    if List.compare_lengths got want = 0 && List.for_all2 glob want got then None else Some (Printf.sprintf "warned:\n%sexpected:\n%s" warned (lines "warns"))
  in
  match outcome with
  | _ when Buffer.length library > 0 -> Some ("a file it needs from outside tests/ warns:\n" ^ Buffer.contents library)
  | _ when mismatched_warnings <> None -> mismatched_warnings
  | Ok (_, out) when goal && failures = [] && globbed expect out && Buffer.contents errors = stderr -> None
  | Ok (sources, out) when failures = [] && globbed expect out && Buffer.contents errors = stderr && !code = exit ->
      (* With the FFI the program is extracted twice, through the extern templates and through the views alone. *)
      let limit = directive src "extract-bytes-at-most" in
      (match extracted name externs true (List.assoc true sources) limit input args envs expect stderr exit with
       | None when externs -> Option.map (fun m -> "without templates: " ^ m) (extracted name externs false (List.assoc false sources) limit input args envs expect stderr exit)
       | r -> r)
  | Ok (_, out) ->
      Some
        (Printf.sprintf "ran, %s"
           (if failures = [] then report out (Buffer.contents errors) !code expect stderr exit
            else "expected an error mentioning " ^ String.concat ", " failures))
  | Error msg when List.for_all (contains msg) failures && failures <> [] -> None
  | Error msg -> Some ("failed: " ^ msg)

let () =
  let names =
    match List.tl (Array.to_list Sys.argv) with
    | [] -> Sys.readdir dir |> Array.to_list |> List.filter (fun f -> Filename.check_suffix f ".sl") |> List.sort compare
    | files -> List.map (fun f -> Filename.remove_extension (Filename.basename f) ^ ".sl") files
  in
  let warned = Buffer.create 64 in
  Env.warn := (fun s -> Buffer.add_string warned s);
  Env.warn_unused := true;
  (try ignore (Lazy.force preloaded) with e -> (match Program.explain "lib/prelude.sl" e with Some m -> prerr_endline m; exit 1 | None -> raise e));
  if Buffer.length warned > 0 then (prerr_string ("lib/prelude.sl warns:\n" ^ Buffer.contents warned); exit 1);
  let jobs = int_of_string (String.trim (In_channel.input_all (Unix.open_process_in "getconf _NPROCESSORS_ONLN"))) in
  let spawn f =
    let name = Filename.chop_suffix f ".sl" in
    let r, w = Unix.pipe () in
    match Unix.fork () with
    | 0 -> Unix.close r; let oc = Unix.out_channel_of_descr w in Marshal.to_channel oc (Option.map (fun m -> name ^ ": " ^ m) (try run_test name with e -> Some (Printexc.to_string e))) []; close_out oc; Unix._exit 0
    | pid -> Unix.close w; (pid, r)
  in
  let collect (pid, r) = let ic = Unix.in_channel_of_descr r in let v : string option = Marshal.from_channel ic in close_in ic; ignore (Unix.waitpid [] pid); v in
  let rec go pending running acc =
    match pending, running with
    | [], [] -> List.rev acc
    | f :: rest, _ when List.length running < jobs -> go rest (running @ [ spawn f ]) acc
    | _, _ :: _ ->
        let ready, _, _ = Unix.select (List.map snd running) [] [] (-1.) in
        let j = List.find (fun (_, r) -> r = List.hd ready) running in
        go pending (List.filter (( != ) j) running) (collect j :: acc)
    | _ :: _, [] -> assert false
  in
  let failures = List.sort compare (List.filter_map Fun.id (go names [] [])) in
  List.iter (fun m -> print_endline ("FAIL " ^ m)) failures;
  Printf.printf "%d tests, %d failures\n" (List.length names) (List.length failures);
  if failures <> [] then exit 1
