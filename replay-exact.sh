#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/exact"
echo 'a43102976c228c5353f3b962e025f13030a212af5052f6bf866de40eca2ce2b2  table.json' | sha256sum -c -
python3 -I -B compare.py
python3 -I -O -B compare.py
python3 -I -B controls.py
