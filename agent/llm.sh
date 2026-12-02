#!/bin/bash
set -eu
DS4=${DS4:-$(cd "$(dirname "$0")/../.." && pwd)/ds4}
PORT=${PORT:-8080} CTX=${CTX:-1048576} SLOTS=${SLOTS:-4} ARGS=${ARGS:-}
usage() {
    cat >&2 <<EOF
usage: $0 [MODEL.gguf]
           start DwarfStar's ds4-server from \$DS4 [$DS4] on MODEL [\$DS4/ds4flash.gguf] in tmux session ds4,
           on port \$PORT [$PORT] with \$CTX [$CTX] tokens of context for each of \$SLOTS [$SLOTS] sessions, logging to
           \$DS4/server.log, passing it the further options in \$ARGS, and wait until it answers; agent/local.sh starts runs
           against it
       $0 stop
EOF
    exit 2
}
up() { curl -sf "localhost:$PORT/v1/models" >/dev/null; }
case "${1:-}" in
stop) tmux kill-session -t ds4 ;;
-*) usage ;;
*)
    [ $# -le 1 ] || usage
    up && { echo "a server already answers on port $PORT" >&2; exit 1; }
    tmux new-session -d -s ds4 -c "$DS4" \
        "./ds4-server -m $(printf %q "${1:-ds4flash.gguf}") --ctx $CTX --batched-session $SLOTS --port $PORT $ARGS > server.log 2>&1"
    until up; do
        tmux has-session -t ds4 2>/dev/null || { echo "ds4-server did not start; see $DS4/server.log" >&2; exit 1; }
        sleep 2
    done
    echo "ds4-server answers on port $PORT; log: $DS4/server.log; attach: tmux attach -t ds4"
    ;;
esac
