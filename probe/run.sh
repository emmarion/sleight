#!/bin/bash
# run.sh ck tag nmoves step [limitKB]: run $BIN from text checkpoint ck for nmoves, checkpoints every step, RSS guard
P=/tmp/claude-0/-home-user/be23af75-af42-5799-a59a-0e991f82910e/scratchpad/p3
CK=$1; T=$2; N=$3; ST=$4; LIM=${5:-${LIM:-10000000}}
cd $P; ulimit -s unlimited
M0=$(head -c 40 $CK | awk 'NR==1{print $2}')
CKS=$(seq $((M0+ST)) $ST $((M0+N)) | tr '\n' ' '); NC=$(echo $CKS | wc -w)
OD0="45 39 20 23 24 26 1 28 43 42 30 137 46 40 33 47 41 0 44"; OJ0="45 39 20 23 24 26 1 28 43 42 30 137 46 40 33 47 41 35 0 44"
OD=${OD:-$OD0}; OJ=${OJ:-$OJ0}
echo "$N 1 $NC 0 $(echo $OD | wc -w) $CKS $OD $(echo $OJ | wc -w) $OJ" > $T.hdr
( cat $T.hdr $CK | /usr/bin/time -v $P/${BIN:-pt} 2> $T.err | gzip -1 > $T.out.gz ) &
pid=$!
( while kill -0 $pid 2>/dev/null; do c=$(pgrep -P $pid -x time); r=$(ps -o rss= --ppid "$c" 2>/dev/null | sort -n | tail -1); echo "$(date +%s) $r"; if [ -n "$r" ] && [ "$r" -gt $LIM ]; then echo "GUARD KILL $r"; kill $(ps --ppid "$c" -o pid=); fi; sleep 10; done ) > $T.rss &
wait $pid; echo "exit $?" >> $T.err
