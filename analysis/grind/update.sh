#!/bin/bash
# On the worker: take the analysis code from private main and restart the grinder. Results and the ledger are kept.
set -e; G=$HOME/.local/state/grind; cd $HOME/Projects/workshop && git fetch -q origin
rm -rf "$G/code.new" && mkdir -p "$G/code.new" && git archive origin/main analysis | tar -x -C "$G/code.new"
rm -rf "$G/code.old"; [ -d "$G/code" ] && mv "$G/code" "$G/code.old"; mv "$G/code.new" "$G/code"
systemctl --user restart grind.service && systemctl --user is-active grind.service
