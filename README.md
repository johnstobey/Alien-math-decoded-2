# Alien-math-decoded-2 — accomplishment and evidence index

Independent formal mathematical verification: finite rings, typed station programs, exact codecs and register dynamics.

## Established accomplishments

Historical audited dossier at 65e0db1 records 350 named theorems and 13 passing harness checks; later README reports a library inventory of 447 declarations, plus 16 separately audited phase experiments (not added to the historical count). The four-symbol single-tape compiler component has exact two-instruction expansion per combined write/move. General multi-tape and complexity-equivalence bridges remain open; no prize-problem proof or cryptographic security claim.

[README.md](README.md) · [lakefile.lean](lakefile.lean) · [lean-toolchain](lean-toolchain) · [lake-manifest.json](lake-manifest.json) · [claim_manifest.json](claim_manifest.json) · [verification/PROOF_DEPENDENCY_MAP.md](verification/PROOF_DEPENDENCY_MAP.md) · [verification/PIPELINE_DEPLOYMENT.md](verification/PIPELINE_DEPLOYMENT.md) · [verification/STATUS.md](verification/STATUS.md) · [verification/POST_MICROCODE.md](verification/POST_MICROCODE.md) · [verification/PHASE_ALIGNMENT.md](verification/PHASE_ALIGNMENT.md) · [verification/CLOSURE_EXECUTION.md](verification/CLOSURE_EXECUTION.md)

## Presentation index

[ACHIEVEMENTS.md](ACHIEVEMENTS.md) · [ARCHITECTURE.md](ARCHITECTURE.md) · [MATHEMATICS.md](MATHEMATICS.md) · [CONTRIBUTIONS.md](CONTRIBUTIONS.md) · [CAPABILITIES.md](CAPABILITIES.md) · [DEMONSTRATIONS.md](DEMONSTRATIONS.md) · [VERIFICATION.md](VERIFICATION.md) · [BENCHMARKS.md](BENCHMARKS.md) · [PROVENANCE.md](PROVENANCE.md) · [STATUS.md](STATUS.md) · [ROADMAP.md](ROADMAP.md) · [CONTINUATION.md](CONTINUATION.md) · [AGENTS.md](AGENTS.md)

## Remaining integration

Conserve formal results; continue the open general multi-tape compiler and remaining atomic obligations in the existing closure register. Reproduce actual pinned build and axiom audit.

---

# Independent Duodenary Mathematics

## Current engineering frontier — 2026-12-04

This independent formal mathematics repository contributes checked finite-residue, affine/canonical representation and operation-integrity results to cross-repository engineering verification. The inspected main commit `435afbdba59a117ee55861dc7f5906cbd425a7de` adds geometric jigsaw, typed semantic and contamination conformance cases; its [Lean proof build passed](https://github.com/johnstobey/Alien-math-decoded-2/actions/runs/45592057931). No open pull request was visible at inspection.

The [cross-repository assessment](https://github.com/johnstobey/Ravenproofs/blob/7df51518bb521666c03b4ee23ef8084b99053905/research/GI-CPRX-TECH-01/REPOSITORY_FRONTIER_ASSESSMENT_2026-12-04.md) records how these scoped mathematical results relate to native encoding, language realization and EBD/RECA. Existing formal proofs remain within their declared assumptions; new EMLR recursive allocation, mixed-carrier and semantic-operation proof obligations require separately checked statements and dependencies. No general English-semantic equivalence, complexity-theoretic closure or whole-system acceptance is inferred from finite conformance. The project retains its independent source and dependency boundaries.

Historical mathematical results, open proof obligations and reproducibility instructions below are preserved.


An independent Lean 4 project about finite residue rings and binary vectors.
No predecessor project is a source or dependency.

[Proof dependency map and next obligation](verification/PROOF_DEPENDENCY_MAP.md)
connects the supplied claims to the checked results and identifies the remaining gaps.

## Mathematical scope

- `ModularCore`: reduction into `ZMod 12` and `ZMod 144`, addition preservation
  and closure, residue identities, station-11 predecessor identities, and
  explicit nonzero zero-divisors.
- `BinaryStructure`: vectors `Fin 12 → ZMod 2`, Hamming weight, the bound 12,
  maximum weight exactly when every coordinate is 1, and the general layer
  cardinality `Nat.choose 12 k` (including weights 0, 1, and 12).
- `BinaryBridge`: explicit additive binary-to-residue maps, exact two-element
  images, injectivity conditions, and obstructions to surjective additive maps
  and unital ring maps. See [the bridge scope](verification/BRIDGE_SCOPE.md).
- `SourceKeys`, `SourceReduction`, `SourceProjection`, `SourceFactorization`:
  exact-key translation, canonical representatives, homogeneous permitted
  projections, support factorization and uniqueness, folding, and key sharing.
  See [the pinned source and proof scope](verification/SOURCE_MODEL.md).
- `TwelveStateStructure`, `AffineStations`, `EncodingIntegrity`: CRT with an
  explicit inverse, the complete cyclic-isometry classification, the 48-element
  affine permutation group, exact-decoding capacity, and a concrete single-error
  correcting repetition codec. See [the structural ledger](verification/STRUCTURAL_LEDGER.md).
- `StationGrammar`, `StationCodec`: a typed operation language with complete
  permutation semantics, exact encoding/decoding on semantic classes, wire
  composition and inverse, and bounded-error recovery. See the
  [worked grammar and codec](verification/STATION_CODEC.md).
- `CipherValidator`: exact arithmetic semantics for the supplied Mod-144
  calculator, periodicity and information-loss proofs, and protected result
  transport. See [source rules and proof boundaries](verification/CIPHER_VALIDATOR.md).
- `SourceKeyRepresentation`: a chosen binary-coordinate cycle of exact order
  twelve, a lossless framed full-key codec, malformed-word rejection, and
  compatible translated-word operations. See [exact scope](verification/KEY_DIRECTIVES.md).
- `RegisterDynamics`, `RegisterBridge`: product operators, subsystem
  projections, exact orbit bounds, and inductive transport of metadata and
  modular relative-phase invariants. See [formal boundaries and dependencies](verification/REGISTER_BRIDGE.md).
- `RegisterNaturality`, `CanonicalArchitecture`: a common naturality interface,
  canonical full-state representation, master invariant induction and bounded-error
  recovery of final and original states. See [exact scope and dependencies](verification/CANONICAL_ENVELOPE.md).
- `PipelineSynthesis`, `PipelineHarness`: arbitrary validated station-program
  composition, exact recovery of initial states, and executable boundary checks.
  See [deployment harness](verification/PIPELINE_DEPLOYMENT.md).
- `MappingBoundary`: an explicit internal map from natural addition to modular
  addition; a general image-closure theorem **assuming** operation preservation;
  and a level-return statement **assuming** the stated level and step values.

The cited source section now has an explicit coefficient model with proved
projection, reduction, folding, and key-sharing identities. The full paper
construction and its Unique Games result are not formalized. Residue-valued
observables require a chosen functional and labeling; no full ring identification
is claimed. Conditional level assumptions are not established for an external source.

## Verification executable

```sh
lake build
lake exe verifyPipeline
```

The executable runs thirteen end-to-end boundary checks and exits nonzero on
failure. See [composition proofs, integration and exact scope](verification/PIPELINE_DEPLOYMENT.md).

## Reproduce

Install [elan](https://github.com/leanprover/elan), then from this directory:

```sh
lake update
lake exe cache get
lake build
python3 scripts/audit.py
```

`lean-toolchain` pins Lean 4.14.0. `lake-manifest.json` locks mathlib v4.14.0
at `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84` and all transitive Git dependencies.
For routine builds, use the committed manifest without running `lake update`.
The cache accelerates dependency compilation; if unavailable, `lake build`
compiles dependencies from their locked sources.

The audit inventories all project theorem declarations, prints their exact
elaborated statements, proof terms, direct dependencies, and transitive axioms,
and fails on placeholders or unexpected axioms. Only `propext`, `Classical.choice`,
and `Quot.sound` are permitted. No project proof uses native evaluation.

GitHub Actions builds and audits on pushes and pull requests. Local and remote
verification outcomes are recorded in `verification/STATUS.md`; a configured
workflow alone is not evidence of a successful remote run.

[Formal alignment and reproducible audit bundles](verification/MILLENNIUM_BRIDGE.md)
state the finite bounds, unproved complexity obligation and release procedure.

The [LaTeX translation monograph](MillenniumPrizeTranslation.tex) and
`scripts/perfect_claim_bundle.sh` provide a PDF audit archive with a complete
theorem index. This does not certify or file a Millennium Prize claim.

[Administrative dossier index](claim_manifest.json),
[cover letter](administrative/COVER_LETTER.md) and
[intake summary](administrative/INTAKE_SUMMARY.md) record the audited baseline
and unresolved prize and legal obligations. Generate a self-contained enclosure
packet with `python3 scripts/build_intake_bundle.py` when the indexed release
assets are present in `dist/`. Verify an extracted packet with the same script's
`--verify-only` option. Large archives remain ignored by Git; a repository clone
alone does not contain those binary enclosures. No institutional filing is made.

[Search-boundary research report](verification/SEARCH_BOUNDARY.md) records the
new reachability decision and global orbit-cover lower bound. The 350-theorem
`claim_manifest.json` and administrative packet remain a historical dossier for
commit `65e0db1`, not an index of subsequent research. Rebuild that historical
packet from its archived revision; current research has its own audit index.

[Atomic bridge specification](verification/ATOMIC_BRIDGE_SPECIFICATION.md)
expands the four missing complexity bridges into 77 explicit obligations and
an acyclic dependency graph. Five initial encoding facts are checked as unnamed
Lean examples. Nineteen named parser and halting theorems additionally close
obligations 1.10–1.12; a subsequent reference-machine module adds 13 more, for 386 named declarations at that revision.
Twelve of 77 atomic obligations are completed, with 65 open. The latest four
completed entries supply definitions, not compiler or complexity-equivalence
proofs. See the [complete execution ledger](verification/CLOSURE_EXECUTION.md). See the
[parser and halting report](verification/COMPLEXITY_ENCODING.md). The general SAT reduction
and polynomial-time machine proof remain absent.

[Guarded Fulgurite SAT experiment](verification/FULGURITE_SAT.md) translates
arbitrary finite Boolean formulas into twelve-position circuits without
consulting an assignment. It proves exact satisfiability preservation, AST-size
preservation, guarded rewrite soundness and a lossless assignment space of
`2^n`. Conditional AND/OR gates are explicit additions; they are not the fixed
cyclic register operator. This adds 22 named theorems (408 total) and closes no
registered machine-simulation or SAT-to-fixed-protocol obligation.

[Anchored phase-alignment experiment](verification/PHASE_ALIGNMENT.md) adds 16
separately audited experimental theorem declarations, outside the 408-library
inventory. A 0/1 phase encoding removes conditional gates via ring arithmetic
and proves an anchored geometric AND criterion. Pairwise zero displacement alone
expresses equality, not Boolean AND. The fixed-operator and complexity bridges
remain open. Run `python3 scripts/audit_phase_alignment.py` after `lake build`.

[Acceptance-normalization batch](verification/ACCEPTANCE_NORMALIZATION.md) closes
entry 1.13 with 22 checked declarations and exact one-transition overhead.
Current library inventory: 430 declarations, plus 16 separately audited phase
experiments. Current atomic register: 13 completed, 64 open. The four-symbol
TM0 compiler (1.14) remains open.

[Post-machine compiler component](verification/POST_MICROCODE.md) provides
actual four-symbol `PrizeMachine` code and 17 supporting theorems, bringing the
library inventory to 447. Each combined source write/move instruction takes
exactly two target instructions. This single-tape component is partial evidence
for 1.14; the general multi-tape compiler remains open, with 64 open entries.


<!-- GI-SYNC-01:PORTFOLIO:v1 -->
## GI-SYNC-01 reconciliation
Preserve existing documented repository scope and interfaces.
Existing documented accomplishments remain within their original verification and acceptance scope.
See GI-SYNC-01.md for integration boundaries.
<!-- GI-SYNC-01:PORTFOLIO:END -->
