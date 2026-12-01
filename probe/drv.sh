#!/bin/bash
# drv.sh ck nchunks chunkmoves step: run chunks back to back with OD/OJ/BIN from env; summary in drv.sum
P=/tmp/claude-0/-home-user/be23af75-af42-5799-a59a-0e991f82910e/scratchpad/p3; cd $P
CK=$1; K=$2; N=$3; ST=$4
for c in $(seq $K); do
  [ -e STOPDRV ] && { echo "STOPDRV" >> drv.sum; break; }
  M0=$(head -c 40 $CK | awk 'NR==1{print $2}'); T=d$M0
  ./run.sh $CK $T $N $ST
  for m in $(seq $((M0+ST)) $ST $((M0+N))); do
    zcat $T.out.gz | sed -n "/^C $m /,+3p" | head -4 > ck$m.txt
    [ $(wc -l < ck$m.txt) -ge 4 ] || { rm -f ck$m.txt; continue; }
    echo "$m $(python3 words.py ck$m.txt | cut -d' ' -f2-) $(python3 span.py ck$m.txt | head -1 | awk '{print "span",$NF}')" >> drv.sum
    LAST=ck$m.txt
  done
  echo "chunk $T: $(grep -h 'User time\|Maximum res' $T.err | awk '{print $NF}' | tr '\n' ' ') $(tail -1 $T.err) $(grep -c 'GUARD' $T.rss)" >> drv.sum
  zcat $T.out.gz | grep -a '^NONE' | head -1 | cut -c1-200 >> drv.sum
  zcat $T.out.gz | grep -ao 'T [0-9]* [0-9]* [0-9]*' | awk '$4>10000000000{print "slow",$2,$3,$4/1e9}' | head -20 >> drv.sum
  grep -q '^exit 0' $T.err || break
  [ "$LAST" = "$CK" ] && break
  E=$(zcat $T.out.gz | grep -a '^END' | awk '{print $2}'); [ "$E" = "$((M0+N))" ] || break
  rm -f $T.out.gz; CK=$LAST
done
echo "drv done $(date +%s)" >> drv.sum
