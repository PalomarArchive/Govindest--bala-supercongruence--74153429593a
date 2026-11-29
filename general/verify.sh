#!/usr/bin/env bash
set -euo pipefail

root=$(cd -- "$(dirname -- "$0")" && pwd)
fc=${OMA_FC:-"$HOME/MathLab/open-math-agents1/.oma/formal-conjectures"}
export PATH="$HOME/.elan/bin:$PATH"

cd "$root"
shasum -a 256 -c SHA256SUMS

cd "$fc"
printf 'Formal Conjectures %s\n' "$(git rev-parse HEAD)"
printf 'Mathlib %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"
lake env lean --version
lake env lean "$root/BalaSupercongruence.lean" | awk '
    /depends on axioms:/ {
        if ($0 !~ / \[propext, Classical.choice, Quot.sound\]$/) bad = 1
        n += 1
    }
    /warning:|error:/ { bad = 1 }
    { print }
    END { exit (bad || n != 3) }
'
