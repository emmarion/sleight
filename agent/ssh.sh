# Host keys are trusted on first use, and do.sh's create removes any cached key for a new droplet's IP, so an
# on-path attacker at first contact could likely impersonate the droplet and receive deploy.env, the rea keys and
# sign-in, and the source, and tamper with fetched results and the cached rea binary. This is an accepted risk.
SSH="ssh -o BatchMode=yes -o StrictHostKeyChecking=accept-new -o ControlMaster=auto -o ControlPath=$HOME/.ssh/pi-cm-%C -o ControlPersist=300"
connect() {
    for _ in $(seq 12); do
        $SSH -o ConnectTimeout=10 "$1" true 2>/dev/null && return
        sleep 5
    done
    $SSH "$1" true
}
