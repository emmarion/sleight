#!/bin/bash
cd /tmp/claude-0/-home-user/be23af75-af42-5799-a59a-0e991f82910e/scratchpad/p3
while ! grep -q '^exit' $1.err 2>/dev/null; do
  echo "$(date +%s) $(zcat $1.out.gz 2>/dev/null | grep -ao 'T [0-9]* [0-9]* [0-9]*' | tail -1) $(tail -1 $1.rss | awk '{print $2}')" >> prog.txt
  sleep 600
done
echo "END $(date +%s)" >> prog.txt
