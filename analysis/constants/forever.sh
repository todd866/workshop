#!/bin/bash
# Keeps the box on the constants search and the in-contact search, round after round, with no agent in the loop.
# Each round is skipped if its output exists, so a restart carries on. Leads (held-out p below 0.01) go to leads.txt.
J=$HOME/.local/state/constants-match; C=$HOME/.local/state/in-contact; cd "$J" || exit 1
next_contact() {   # when the in-contact search has nothing running, start the next block of 1000 seeds
  pgrep -f "in_contact/run.py" >/dev/null && return
  b=$(cat "$C/next_seed" 2>/dev/null || echo 2000); echo $((b + 1000)) > "$C/next_seed"
  (cd "$C" && setsid nice -n 15 python3 analysis/in_contact/run.py "$C/out" --jobs 8 --seeds "$b:$((b + 1000))" >> "$C/log.txt" 2>&1 < /dev/null &)
}
r=1
while true; do
  next_contact
  case $r in 1) P=41;; 2) P=43;; *) P=47;; esac
  B=$(( r < 4 ? 0 : (r - 3) * 500 ))
  o="round${r}_p${P}_b${B}"
  if [ ! -s "$o.txt" ]; then
    nice -n 10 python3 -I cross.py codata2022.txt --primes $P --bd-offset $B --backdrops 500 --jobs 12 --out "$o.json" > "$o.part" 2>&1 && mv "$o.part" "$o.txt"
    awk -v o="$o" '/p here/ { if ($(NF) + 0 < 0.01) print o": "$0 }' "$o.txt" >> leads.txt
  fi
  r=$((r + 1)); sleep 5
done
