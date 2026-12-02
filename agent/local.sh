#!/bin/bash
set -eu
URL=${PI_LOCAL_URL:-http://localhost:8080/v1}
usage() {
    echo "usage: $0 [--copies N] [--wait] PI-ARGS...   start N [1] copies of pi.py PI-ARGS (paths relative to agent/), each in its own tmux session, with the model that the server at \$PI_LOCAL_URL [$URL] serves, such as agent/llm.sh's, passing on PI_* variables; --wait returns once every session ends" >&2
    exit 2
}
wait= copies=1
while :; do
    case "${1:-}" in
    --wait) wait=1; shift ;;
    --copies) [[ ${2:-} =~ ^[1-9][0-9]*$ ]] || usage; copies=$2; shift 2 ;;
    *) break ;;
    esac
done
[ $# -ge 1 ] || usage
cd "$(dirname "$0")"
command -v ocamlfind >/dev/null || eval "$(opam env)"
model=${PI_LOCAL_MODEL:-$(curl -sf "$URL/models" | python3 -c 'import json, sys; print(json.load(sys.stdin)["data"][0]["id"])')} ||
    { echo "no model server answers at $URL; start one with agent/llm.sh" >&2; exit 1; }
vars=(-e "PATH=$PATH" -e PI_PROVIDER=local -e "PI_LOCAL_MODEL=$model")
while IFS= read -r v; do [ -n "$v" ] && vars+=(-e "$v"); done < <(env | grep -E '^PI_' | grep -vE '^PI_(PROVIDER|LOCAL_MODEL)=' || true)
stamp=$(date +%Y%m%d-%H%M%S) names=()
mkdir -p results
for i in $(seq "$copies"); do
    name=$stamp$([ "$copies" = 1 ] || echo "-$i") log=results/$name.log
    tmux new-session -d -s "pi-$name" -c "$PWD" "${vars[@]}" "./pi.py$(printf ' %q' "$@") 2>&1 | tee -a $log"
    names+=("$name")
    echo "started pi.py with $model in tmux session pi-$name, logging to agent/$log; attach: tmux attach -t pi-$name"
done
if [ -n "$wait" ]; then
    for name in "${names[@]}"; do
        while tmux has-session -t "pi-$name" 2>/dev/null; do sleep 5; done
        echo "$name: $(tail -n 1 "results/$name.log")"
    done
fi
