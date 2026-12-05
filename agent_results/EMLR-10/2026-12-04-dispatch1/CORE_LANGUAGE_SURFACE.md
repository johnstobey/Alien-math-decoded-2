# Core language surface inventory (checkout e0c1a79)

This inventory records the Lean surface actually present in this checkout. It
does not infer the unavailable Correspondence/Geometry/Temporal/Course API.

| Existing declaration | Source location | Core-language role |
|---|---|---|
| `IndependentDuodenary.station`, `superstation` | `IndependentDuodenary/ModularCore.lean:12-13` | Natural-number constructors for `ZMod 12` and `ZMod 144` values. |
| `IndependentDuodenary.station_add`, `superstation_add` | `IndependentDuodenary/ModularCore.lean:29-35` | Cast/addition compatibility for residue constants. |
| `IndependentDuodenary.AffineStationParameter`, `affineStationApply`, `affineStationCompose`, `affineStationInverse` | `IndependentDuodenary/AffineStations.lean:7-24` | Kernel affine operators and composition/inversion on `ZMod 12`. |
| `IndependentDuodenary.affine_station_composition`, `affine_station_permutation_injective` | `IndependentDuodenary/AffineStations.lean:24-39` | Composition action law and uniqueness of affine operation representations. |
| `IndependentDuodenary.StationExpr`, `stationMeaning` | `IndependentDuodenary/StationGrammar.lean:6-22` | Existing syntax and semantics for identity, shift, reflection, scale, composition and inverse on `ZMod 12`. |
| `IndependentDuodenary.station_compile_correct` | `IndependentDuodenary/StationGrammar.lean:52-63` | Verified link from expression compilation to kernel permutation semantics. |
| `IndependentDuodenary.same_station_meaning_correct` | `IndependentDuodenary/StationGrammar.lean:91-95` | Decidable semantic equality backed by the compiler correctness theorem. |
| `IndependentDuodenary.twelveCRT`, `crtReconstruct`, `crt_reconstruct_original` | `IndependentDuodenary/TwelveStateStructure.lean:8-24` | CRT coordinate conversion and reconstruction on `ZMod 12`. |
| `IndependentDuodenary.rotateStation`, `reflectStation`, `antipode` | `IndependentDuodenary/TwelveStateStructure.lean:26-42` | Existing rotation, reflection and shift-by-six antipode operations. |
| `IndependentDuodenary.reflection_involution`, `antipode_involution`, `antipode_fixed_point_free` | `IndependentDuodenary/TwelveStateStructure.lean:35-46` | Verified reflection/antipode laws. |
| `IndependentDuodenary.RegisterState`, `RegisterPhase`, `registerCycle`, `registerStep`, `phaseAdvance` | `IndependentDuodenary/RegisterDynamics.lean:10-31` | Existing *structured-key* register operations; these are not `ZMod 144` scalar-register operations. |
| `IndependentDuodenary.register_cycle_iterate`, `register_cycle_period_iff`, `register_cycle_phase` | `IndependentDuodenary/RegisterDynamics.lean:65-100` | Register iteration and phase laws in the structured-key layer. |

No declarations named `Correspondence`, `Geometry`, `Temporal`, or `Course`
were found in this checkout. In particular the requested element mapping,
sector coordinates, temporal parity, family quartets, and chart-fragment
bridge are not present here and are not claimed by this inventory. The
dispatch's exact verified kernel mapping must be reconciled with this checkout
before broader operator parity can be certified.
