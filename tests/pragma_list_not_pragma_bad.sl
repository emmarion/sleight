; Only a `;!` line is a pragma (sections 1 and 4): a list headed by the raw name `;!` is an ordinary form.
(#";!" warn Succ slow)
; error: tests/pragma_list_not_pragma_bad.sl:2:1: error: unbound name `#";!"`
