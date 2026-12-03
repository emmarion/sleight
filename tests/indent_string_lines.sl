; expect: "hello\n    world\n\tdone"
(let ((many s))
  "hello
    world
	done") s
