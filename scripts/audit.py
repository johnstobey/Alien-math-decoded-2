#!/usr/bin/env python3
"""Inventory theorem statements and ask Lean for proof terms and transitive axioms."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent.parent


def scoped_theorem_names(text):
    """Return (scope-relative name, full name) for each theorem, tracking namespace blocks."""
    stack, found = [], []
    for line in text.splitlines():
        m = re.match(r'namespace\s+(\S+)\s*$', line)
        if m:
            stack.append(m[1])
            continue
        m = re.match(r'end\s+(\S+)\s*$', line)
        if m and stack and stack[-1] == m[1]:
            stack.pop()
            continue
        m = re.match(r'(?:theorem|lemma)\s+(\w+)', line)
        if m:
            scope = stack[1:] if stack[:1] == ['IndependentDuodenary'] else stack
            rel = '.'.join([*scope, m[1]])
            found.append((rel, f'IndependentDuodenary.{rel}'))
    return found
modules = [root / 'IndependentDuodenary.lean', *sorted((root / 'IndependentDuodenary').rglob('*.lean'))]
names = []
support_modules = [root / "PipelineMain.lean", *sorted((root / "examples").glob("*.lean"))]
for path in [*modules, *support_modules]:
    text = path.read_text()
    if re.search(r'\b(sorry|admit|native_decide|axiom)\b', text):
        sys.exit(f'Forbidden proof placeholder, native evaluator, or axiom in {path.name}')
    if path in modules:
        names.extend(full for _, full in scoped_theorem_names(text))
if not names:
    sys.exit('No theorems found')
commands = ['import IndependentDuodenary', 'import Lean.Util.FoldConsts', 'set_option pp.proofs true']
for name in names:
    commands += [f'#print {name}', f'#print axioms {name}']
    commands += [f'run_cmd do\n  let env ← Lean.getEnv\n  let some ci := env.find? ``{name} | throwError \"Missing theorem\"\n  Lean.logInfo m!\"DIRECT DEPENDENCIES {name}: {{ci.getUsedConstantsAsSet.toList}}\"']
file = root / '.lake' / 'ProofAudit.lean'
file.write_text('\n'.join(commands) + '\n')
result = subprocess.run(['lake', 'env', 'lean', str(file)], cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(result.stdout, end='')
if result.returncode:
    sys.exit(result.returncode)
axiom_results = re.findall(
    r"'(IndependentDuodenary\.[\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
    result.stdout,
)
if len(axiom_results) != len(names) or {n for n, _ in axiom_results} != set(names):
    sys.exit('Incomplete axiom audit')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, axiom_text in axiom_results:
    used = set(re.findall(r'[\w.]+', axiom_text))
    if not used <= allowed:
        sys.exit(f'Unexpected axioms in {name}: {used - allowed}')
print(f'AUDIT PASSED: {len(names)} theorem declarations; only standard Lean axioms permitted.')
