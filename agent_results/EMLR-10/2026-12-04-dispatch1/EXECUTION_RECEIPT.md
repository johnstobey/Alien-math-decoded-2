# EXECUTION RECEIPT — EMLR-10 Landing 2

```yaml
schema: EMLR-01/execution-receipt/1
task: EMLR-10
subtask: recursiverse-core-grammar-landing (dispatch 2, "landing 2")
status: PARTIAL
date_utc: "2026-12-05T02:21:26Z"
worker: Goose (EMLR-10 landing session, 2026-12-04)
worktree: /Users/johntobey/emlr10-wt
branch: agent/EMLR-10 (from origin/main e0c1a79)
```

## Status rationale (why PARTIAL, not COMPLETE)

EMLR-10 as scoped in GRAMMAR_CORE_V01.md is deliberately a first slice. Landed:
single-frame scalar-register language over ZMod 144 (id/add/mul/compose/apply),
WF judgment, denotation, 5 theorems, 4 verified examples. Not present and NOT
claimed: multi-register frames, parser/text layer, temporal or course
operators, verified ZMod 12 → ZMod 144 embedding (declared open in the grammar
doc — preserved verbatim). Additionally, `lake build` covers the repo's three
default targets only; the EMLR10/ sources are NOT a lakefile module (lakefile
is outside this dispatch's permitted edit scope) — they are compiled and
axiom-audited via `lake env lean`, with a Core.olean emitted into
`.lake/build/lib/EMLR10/` so `import EMLR10.Core` resolves. Compiling subset
landed; nothing held back for lack of compile success.

## Session history (disclosure)

1. Landing dispatch 1: two prior worker sessions DIED before landing (their
   substantive residue — CORE_LANGUAGE_SURFACE.md, GRAMMAR_CORE_V01.md,
   EMLR10/Core.lean, EMLR10/CoreExamples.lean — was preserved by the
   principal and copied into this worktree; those files are the input to this
   receipt). Failure mode recorded for dispatch 1 land attempt: git sandbox
   could not create refs/ (permissions); principal performed the git work
   (worktree + branch) out of band.
2. Landing 2 (this session): everything executed inside
   /Users/johntobey/emlr10-wt on agent/EMLR-10 with full write access.
   No STOP file present at start (/Users/johntobey/COMMITTEE-WORKSPACE/TASKS/
   EMLR-02-03/STOP: absent, verified 2026-12-04 ~19:43 -06:00).

## Steps executed

| Step | Command | Result | Evidence file |
|---|---|---|---|
| 1 | `lake exe cache get` | EXIT=0, 2m56.4s (cache mostly warm) | MATHLIB_CACHE_GET.log |
| 2 | `lake build` (full project) | EXIT=0, "Build completed successfully", 1199 targets, 26m41.7s | BUILD_LOG_FULL.log |
| 3 | `lake env lean EMLR10/Core.lean` (1st) | EXIT=1: 2 errors (see Fixes) | CORE_COMPILE_FIRST_ATTEMPT.log |
| 3' | `lake env lean EMLR10/Core.lean` (fixed) | EXIT=0 | CORE_COMPILE_FINAL.log |
| 3'' | `lake env lean -o .lake/build/lib/EMLR10/Core.olean EMLR10/Core.lean` | EXIT=0 | CORE_OLEAN_EMISSION.log |
| 4 | `lake env lean EMLR10/CoreExamples.lean` (1st) | EXIT=1: unknown module prefix 'EMLR10' (no olean yet) | EXAMPLES_FIRST_ATTEMPT.log |
| 4' | re-run after olean emission | EXIT=0; #eval output: `12` then `11` | EXAMPLES_FINAL.log |
| 5 | `#print axioms` (in Core.lean) | 5/5 clean, zero sorryAx | AXIOM_REPORT.txt |

## Fixes applied (every fix recorded)

1. EMLR10/Core.lean `denote` apply arm: `| .apply fn x => denote fn x` had
   type ZMod 144, mismatching the match's ZMod 144 → ZMod 144. Changed to
   `| .apply fn x => fun _ => denote fn x` (constant map retaining the
   endomorphism type; evaluates fn at the explicit argument). Fix comment
   inline in source. GRAMMAR_CORE_V01.md Denotation bullet amended to match.
2. EMLR10/Core.lean `denote_reflection_is_kernel_reflection`: `rfl` fails —
   `stationMeaning .reflect` is `affineStationPermutation (-1, 0)` whose
   application is not definitionally `reflectStation x = -x` (units-coercion
   chain). Proof replaced by pointwise simp over
   `stationMeaning/affineStationPermutation/affineStationApply` with inner
   `simp [reflectStation]`. Statement UNCHANGED. This eliminated the sorryAx
   leakage the first attempt's error recovery had produced in
   `denote_add_is_kernel_add` / `denote_reflection_is_kernel_reflection`
   (side effect of the failed match elaboration; the theorems themselves were
   never weakened).
3. Build-system note (not a source edit): no lakefile.lean change was made;
   EMLR10 compiled out-of-band per the dispatch's edit-scope rule.

## Environment

Lean 4.14.0 (lean-toolchain), Mathlib pinned 4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84,
macOS Darwin arm64. No new axioms; no Mathlib/source edits outside EMLR10/
and the two grammar docs; the two EDP OBSERVE entries in the main checkout
were not touched (this is a separate worktree).

## Example outputs (EMLR10/CoreExamples.lean, verbatim)

```
12
11
```

`12` = `run exampleProgram 3` (mul 2 then add 6). `11` =
`stationMeaning reflAfterAntipode 7` (shift 6 then reflect: 7→1→11). All four
`by decide` examples typechecked/verified (exit 0 requirement).

## Artifacts (this directory)

AXIOM_REPORT.txt, BUILD_LOG_FULL.log, MATHLIB_CACHE_GET.log,
CORE_COMPILE_FIRST_ATTEMPT.log, CORE_COMPILE_FINAL.log,
CORE_OLEAN_EMISSION.log, EXAMPLES_FIRST_ATTEMPT.log, EXAMPLES_FINAL.log,
CORE_LANGUAGE_SURFACE.md (moved from repo root), GRAMMAR_CORE_V01.md (moved
from repo root, one bullet amended), EXECUTION_RECEIPT.md (this file),
SHA256SUMS.txt. Lean sources remain at repo paths EMLR10/Core.lean and
EMLR10/CoreExamples.lean per dispatch instruction (not duplicated here).
