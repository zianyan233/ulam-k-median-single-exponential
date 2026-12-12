#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/../lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
lean --version | grep -F 'version 4.33.1'
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
export LEAN_PATH="$work:$LEAN_PATH"
for f in Orders Segments Charge Plans Cohorts Split Absent Accounting Audit; do
    echo "Checking $f"
    lean -j2 -DwarningAsError=true -o "$work/$f.olean" "$f.lean" 2>&1 | tee "$work/$f.log"
done
python3 -B - "$work" <<'PY'
import re
import sys
from pathlib import Path
root=Path(sys.argv[1])
modules='Orders Segments Charge Plans Cohorts Split Absent Accounting'.split()
expected=[]
for f in modules+['Audit']:
    src=Path(f+'.lean').read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b',src):
        raise SystemExit('Unexpected token: '+f)
    if f!='Audit' and (root/(f+'.log')).read_text().strip():
        raise SystemExit('Diagnostics in '+f)
    expected.extend('Ulam.'+x for x in re.findall(r'^theorem (\S+)',src,re.M))
names=re.findall(r'^#print axioms (\S+)',Path('Audit.lean').read_text(),re.M)
out=(root/'Audit.log').read_text().splitlines()
if names!=expected or len(set(names))!=70 or len(out)!=len(names):
    raise SystemExit('Missing or duplicate declaration or probe')
for name,msg in zip(names,out):
    if msg=="'"+name+"' does not depend on any axioms":
        continue
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",msg)
    if not m or m[1]!=name or not set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('Unexpected dependency: '+msg)
print('Verified declaration probes:',len(names))
PY
