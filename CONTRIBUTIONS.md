# Comparative contributions

Baseline: Standard finite algebra, Lean proof assistants, typed codecs and verified compiler simulation.

Original contribution: Explicit finite source-to-register bridges and executable station semantics with independently inspectable proof dependencies. Mathematical primitives are established; no unsearched priority claim.

Correctness: Historical audited dossier at 65e0db1 records 350 named theorems and 13 passing harness checks; later README reports a library inventory of 447 declarations, plus 16 separately audited phase experiments (not added to the historical count). The four-symbol single-tape compiler component has exact two-instruction expansion per combined write/move. General multi-tape and complexity-equivalence bridges remain open; no prize-problem proof or cryptographic security claim.

Usefulness: Machine-checked specifications and scoped inverse/transport evidence for implementers.

Performance: 13 harness checks at historical 350-theorem dossier baseline, later 447 library declarations and separately audited 16 phase experiments; not a runtime benchmark or summed count. Two target instructions per single-tape combined source operation is a formal local overhead, not whole-compiler complexity. Compare fixed finite workloads with ordinary modular implementations and measure build time, execution time, memory and exact output parity.

Qualitative comparison, not exhaustive prior art. [README.md](README.md) · [lakefile.lean](lakefile.lean) · [lean-toolchain](lean-toolchain) · [lake-manifest.json](lake-manifest.json) · [claim_manifest.json](claim_manifest.json) · [verification/PROOF_DEPENDENCY_MAP.md](verification/PROOF_DEPENDENCY_MAP.md) · [verification/PIPELINE_DEPLOYMENT.md](verification/PIPELINE_DEPLOYMENT.md) · [verification/STATUS.md](verification/STATUS.md) · [verification/POST_MICROCODE.md](verification/POST_MICROCODE.md) · [verification/PHASE_ALIGNMENT.md](verification/PHASE_ALIGNMENT.md) · [verification/CLOSURE_EXECUTION.md](verification/CLOSURE_EXECUTION.md)

Frozen inspection: `456d1da8bd295aeb44ff5c7c7854a0729bfacadf` (main). Historical evidence is not a fresh execution or acceptance receipt.


<!-- GI-SYNC-01:PORTFOLIO:v1 -->
## GI-SYNC-01 reconciliation
Preserve original authorship and established contributions. Synchronization supplies source-qualified correspondence, not new theorems or proof of native equivalence.
<!-- GI-SYNC-01:PORTFOLIO:END -->
