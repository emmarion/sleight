#!/bin/bash
# bld.sh out [worktree]: build the probe harness
P=/tmp/claude-0/-home-user/be23af75-af42-5799-a59a-0e991f82910e/scratchpad/p3
O=$1; W=${2:-/home/user/sleight-probe3}; cd $W; ulimit -s unlimited; rm -rf $P/$O $P/$O.build
/usr/bin/time -f "build %e s %M KB" _build/release/slc bb/l3c10-runh0.sl $(cat $P/list.txt) bb/l3c10-bstr-h.sl $P/${PROBE:-probe-d.sl} $P/maint.sl --build $P/$O > $P/$O.blog 2>&1
echo "exit $?" >> $P/$O.blog
