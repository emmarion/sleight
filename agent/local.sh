#!/bin/bash
set -eu
URL=${PI_LOCAL_URL:-http://localhost:8080/v1}
wait=
[ "${1:-}" = --wait ] && { wait=1; shift; }
[ $# -ge 1 ] || {
    echo "usage: $0 [--wait] PI-ARGS...   start pi.py PI-ARGS (paths relative to agent/) in a tmux session, with the model that the server at \$PI_LOCAL_URL [$URL] serves, such as agent/llm.sh's, passing on PI_* variables; --wait returns once the session ends" >&2
    exit 2
}
cd "$(dirname "$0")"
command -v ocamlfind >/dev/null || eval "$(opam env)"
model=${PI_LOCAL_MODEL:-$(curl -sf "$URL/models" | python3 -c 'import json, sys; print(json.load(sys.stdin)["data"][0]["id"])')} ||
    { echo "no model server answers at $URL; start one with agent/llm.sh" >&2; exit 1; }
vars=(-e "PATH=$PATH" -e PI_PROVIDER=local -e "PI_LOCAL_MODEL=$model")
while IFS= read -r v; do [ -n "$v" ] && vars+=(-e "$v"); done < <(env | grep -E '^PI_' | grep -vE '^PI_(PROVIDER|LOCAL_MODEL)=' || true)
stamp=$(date +%Y%m%d-%H%M%S) log=results/$stamp.log
mkdir -p results
tmux new-session -d -s "pi-$stamp" -c "$PWD" "${vars[@]}" "./pi.py$(printf ' %q' "$@") 2>&1 | tee -a $log"
echo "started pi.py with $model in tmux session pi-$stamp, logging to agent/$log; attach: tmux attach -t pi-$stamp"
if [ -n "$wait" ]; then
    while tmux has-session -t "pi-$stamp" 2>/dev/null; do sleep 5; done
    tail -n 1 "$log"
fi
