#!/bin/bash
cd /tmp/claude-0/-home-user/be23af75-af42-5799-a59a-0e991f82910e/scratchpad/p3
for i in 45 39 20 23 24 26 1 28 43 42 30 137 46 40 33 47 41 0 44; do
  OD="$i 0" OJ="$i 0" BIN=pt4 timeout 600 ./run.sh $1 ix$i 1 1 > /dev/null 2>&1
  echo "$i $(grep 'User time' ix$i.err | awk '{print $NF}') $(zcat ix$i.out.gz 2>/dev/null | grep -ao '| .*' | head -1)" >> idx.sum
  rm -f ix$i.*
done
echo done >> idx.sum
