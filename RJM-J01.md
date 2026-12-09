# RJM–J01 — Reconciliation of the Two Sets of 48

**Revision:** 1.1 · 2026-12-08 · Repository implementation handoff  
**Disposition:** mathematical derivation and reference execution complete; Lean source supplied for targeted compilation and proof verification.  
**Publication targets:** `johnstobey/Ravenproofs` and `johnstobey/The-Duodenary-Mathematical-Proof-Atlas-`.  
**Canonical integration base:** `johnstobey/Alien-math-decoded-2` at commit `560f0a54011f058778d4e0d277cd3ca17152a5f9` (Lean 4.14.0).

This revision conserves the established HM48 register, Revised Register of 168 Architectural Insights (including AM0.01–AM11.04), and the six-layer Clearing/Alignment/RECA/EDP architecture and its 24 insights from *Isomorphic Prose Analysis*. The three supplied modules are additive: no replacement of the existing kernel, affine compiler, key carrier, legacy CLI or admission implementation is authorized by this handoff.

## I. Exact mathematical reconciliation

Let \(K=\mathbb Z/12\mathbb Z\). Its affine automorphism group is \(G=K\rtimes K^\times\), with \(K^\times=\{1,5,7,11\}\). Each element has a unique representation

\[
f_{a,b}(k)=ak+b\pmod{12},\qquad |G|=4\cdot12=48.
\]

\[
f_{a,b}\circ f_{c,d}=f_{ac,ad+b},\qquad f_{a,b}^{-1}=f_{a^{-1},-a^{-1}b}.
\]

The two inventories are complementary levels: the 48 affine classes are reversible point transformations; the 48 HM operators include point transformations, positional records, and generated configurations. The reconciliation is typed, not a one-to-one assignment of historical HM identifiers to unrelated affine classes. A genuine 48-to-48 bijection is obtained in Section III by orienting both constituent polygons independently.

## II. Exact partition of all 48 HM algorithms

Let \(T_b(x)=x+b\), \(S_a(x)=ax\), \(J(x)=x+6\), and \(R(x)=7-x\) modulo 12. Their affine parameters are \((1,b),(a,0),(1,6),(11,7)\). The StationGrammar reflection is \((11,0)\); Tobey reflection is exactly \(T_7\circ S_{11}\). Every affine element is \(T_b\circ S_a\), as realized by `expressionFromParameter`.

Use A for exact affine point maps, B for affine-generated compositions with tuple construction, and C for higher-order positional records. The underlying bodies are

\[
P_k=(k,k\bmod4,k\bmod3,J(k),R(k)),\quad
A_k=(k,k+4,k+8),\quad B_k=(k,k+3,k+6,k+9).
\]

All coordinates below are residues modulo 12.

| C: identifier | Positional record | A: identifier | Affine parameters |
|---|---|---|---|
| H01 | (0, 0, 0, 6, 7) | H13 | (1, 0) |
| H02 | (1, 1, 1, 7, 6) | H14 | (1, 1) |
| H03 | (2, 2, 2, 8, 5) | H15 | (1, 2) |
| H04 | (3, 3, 0, 9, 4) | H16 | (1, 3) |
| H05 | (4, 0, 1, 10, 3) | H17 | (1, 4) |
| H06 | (5, 1, 2, 11, 2) | H18 | (1, 5) |
| H07 | (6, 2, 0, 0, 1) | H19 | (1, 6) |
| H08 | (7, 3, 1, 1, 0) | H20 | (1, 7) |
| H09 | (8, 0, 2, 2, 11) | H21 | (1, 8) |
| H10 | (9, 1, 0, 3, 10) | H22 | (1, 9) |
| H11 | (10, 2, 1, 4, 9) | H23 | (1, 10) |
| H12 | (11, 3, 2, 5, 8) | H24 | (1, 11) |

| B: identifier | Triangle | B: identifier | Square |
|---|---|---|---|
| M01 | (0, 4, 8) | M13 | (0, 3, 6, 9) |
| M02 | (1, 5, 9) | M14 | (1, 4, 7, 10) |
| M03 | (2, 6, 10) | M15 | (2, 5, 8, 11) |
| M04 | (3, 7, 11) | M16 | (3, 6, 9, 0) |
| M05 | (4, 8, 0) | M17 | (4, 7, 10, 1) |
| M06 | (5, 9, 1) | M18 | (5, 8, 11, 2) |
| M07 | (6, 10, 2) | M19 | (6, 9, 0, 3) |
| M08 | (7, 11, 3) | M20 | (7, 10, 1, 4) |
| M09 | (8, 0, 4) | M21 | (8, 11, 2, 5) |
| M10 | (9, 1, 5) | M22 | (9, 0, 3, 6) |
| M11 | (10, 2, 6) | M23 | (10, 1, 4, 7) |
| M12 | (11, 3, 7) | M24 | (11, 2, 5, 8) |

Partition: A = 12; B = 24; C = 12. With B interpreted strictly as group-valued compositions, B = 0 and C = 36, including the 24 affine-generated configurations. The triangle and square operations have codomains distinct from the affine group.

\[
A_k=(T_0(k),T_4(k),T_4^2(k)),\quad T_4^3=T_0;
\]
\[
B_k=(T_0(k),T_3(k),T_3^2(k),T_3^3(k)),\quad T_3^4=T_0.
\]

Thus M01–M12 are orbit constructors over H17; M13–M24 are orbit constructors over H16. H01–H12 retain their full positional records and source identities.

## III. Oriented Jigsaw frame: the exact 48-to-48 bijection

Define explicit **sign** maps (not raw residues):

\[
\chi_4(a)=\begin{cases}+1&a\equiv1\pmod4\\-1&a\equiv3\pmod4\end{cases},\qquad
\chi_3(a)=\begin{cases}+1&a\equiv1\pmod3\\-1&a\equiv2\pmod3.\end{cases}
\]

Let \(\epsilon_4=\chi_4(a)\), \(\epsilon_3=\chi_3(a)\). The independent oriented polygons are

\[
A_{k,\epsilon_3}=(k,k+4\epsilon_3,k+8\epsilon_3),\quad
B_{k,\epsilon_4}=(k,k+3\epsilon_4,k+6\epsilon_4,k+9\epsilon_4).
\]

Let \(F(k,\epsilon_4,\epsilon_3)=(A_{k,\epsilon_3},B_{k,\epsilon_4})\), with its distinguished shared anchor and ordered traversals retained.

| a | Square sign χ₄ | Triangle sign χ₃ |
|---|---|---|
| 1 | +1 | +1 |
| 5 | +1 | −1 |
| 7 | −1 | +1 |
| 11 | −1 | −1 |

\[
f_{a,b}\longleftrightarrow F(b,\chi_4(a),\chi_3(a)),\qquad
\boxed{a=9\epsilon_4+4\epsilon_3\pmod{12},\quad b=k}.
\]

The four sign choices give the four unit multipliers, with 12 possible anchors: \(12\cdot2\cdot2=48\). The image of the reference square and triangle under \(f\) is exactly the corresponding oriented frame. Orientation is encoded as `Bool` in Lean (`true` = +1, `false` = −1); `orientationSign` interprets it in the ring. The Lean `chi4`/`chi3` return those orientation codes; the mathematical sign maps above are their interpretation by `orientationSign`.

For an already affine function, three observations recover the canonical parameters:

\[
f(4)-f(3)=4a+b-(3a+b)=a,\qquad f(0)=b.
\]

\[
\boxed{a=f(4)-f(3)\pmod{12},\quad b=f(0)}.
\]

The three observations uniquely separate affine functions. They do not certify that an arbitrary function is affine. The original unordered polygons alone do not preserve orientation and cannot give this bijection.

**Lean binding:** `OrientedFrame.lean`, namespace `IndependentDuodenary.RJMJ01`; `compileFrame`, `decompileFrame`, `frameEquiv`, both round trips, `station_three_point_reconstruction`, `affine_three_points_separate`, polygon vertex correctness and `oriented_frame_card`.

## IV. CRT factorization

The existing `twelveCRT` and `crtReconstruct` realize

\[
K\cong\mathbb Z_4\times\mathbb Z_3,\quad e=k\bmod4,\quad m=k\bmod3,\quad k=9e+4m\pmod{12}.
\]

\[
\operatorname{Aff}(K)\cong\operatorname{Aff}(\mathbb Z_4)\times\operatorname{Aff}(\mathbb Z_3),\qquad 48=8\cdot6.
\]

The factor maps are \(e'=a_4e+b_4\pmod4\) and \(m'=a_3m+b_3\pmod3\). The inverse reconstructs \(a=9a_4+4a_3\), \(b=9b_4+4b_3\) modulo 12. These are raw CRT residues in this equation, unlike the sign notation of Section III.

### IV.1. Full 8 × 6 affine register

Rows are \((a_4,b_4)\); columns are \((a_3,b_3)\); cells are \((a,b)\).

| 4 \ 3 | (1, 0) | (1, 1) | (1, 2) | (2, 0) | (2, 1) | (2, 2) |
|---|---|---|---|---|---|---|
| (1, 0) | (1, 0) | (1, 4) | (1, 8) | (5, 0) | (5, 4) | (5, 8) |
| (1, 1) | (1, 9) | (1, 1) | (1, 5) | (5, 9) | (5, 1) | (5, 5) |
| (1, 2) | (1, 6) | (1, 10) | (1, 2) | (5, 6) | (5, 10) | (5, 2) |
| (1, 3) | (1, 3) | (1, 7) | (1, 11) | (5, 3) | (5, 7) | (5, 11) |
| (3, 0) | (7, 0) | (7, 4) | (7, 8) | (11, 0) | (11, 4) | (11, 8) |
| (3, 1) | (7, 9) | (7, 1) | (7, 5) | (11, 9) | (11, 1) | (11, 5) |
| (3, 2) | (7, 6) | (7, 10) | (7, 2) | (11, 6) | (11, 10) | (11, 2) |
| (3, 3) | (7, 3) | (7, 7) | (7, 11) | (11, 3) | (11, 7) | (11, 11) |

### IV.2. Harmonic factorization

| Operation | Elemental coordinate e | Modal coordinate m |
|---|---|---|
| Positional identity | recover e | recover m |
| Angular transformation | translate e | translate m |
| Triangle | fixed e | traverse m |
| Square | traverse e | fixed m |
| Jigsaw intersection | elemental constraint | modal constraint |
| Antipode | add 2 | identity |

As sets, \(A_k=\{e\}\times\mathbb Z_3\), \(B_k=\mathbb Z_4\times\{m\}\), and \(A_k\cap B_k=\{k\}\). For example, M11 and M23 intersect at station 10.

### IV.3. Incidence and antipodal invariance (corrected)

For every affine permutation \(g\),

\[
g[A_k]=A_{g(k)},\qquad g[B_k]=B_{g(k)},
\]
\[
\boxed{g[A_k\cap B_k]=g[A_k]\cap g[B_k]}.
\]

Every admissible multiplier is odd, hence \(gJ=Jg\). The affine group preserves triangle/square incidence and antipodal closure; directed differences transform by the multiplier \(a\).

### IV.4. Metric versus incidence invariance

The 12 translations preserve directed differences and cyclic distance. The 24 dihedral operations (a = 1 or 11) preserve cyclic distance. All 48 affine operations preserve the incidence structure, but a = 5 or 7 can change cyclic distances: e.g. a 30° separation can become 150°. The `affine_five_changes_cyclic_distance` theorem establishes this distinction.

## V. Recursive cyclic depths

For \(n\ge1\), let \(K_n=\mathbb Z/12^n\mathbb Z\). CRT gives \(K_n\cong\mathbb Z/4^n\mathbb Z\times\mathbb Z/3^n\mathbb Z\). Define integers

\[
u_n=(3^n)^{-1}\bmod4^n,\quad v_n=(4^n)^{-1}\bmod3^n,
\]
\[
E_n=3^n u_n\bmod12^n,\quad M_n=4^n v_n\bmod12^n.
\]

Then \(k=E_ne+M_nm\pmod{12^n}\), with \(E_n^2=E_n\), \(M_n^2=M_n\), \(E_nM_n=0\), \(E_n+M_n=1\) in \(K_n\). At n = 1 the coefficients are (9,4); at n = 2 they are (81,64). The mod-144 ring is distinct from the Cartesian square of the mod-12 ring (see Alien Math Decoded I, `Z144Resolution.lean`).

\[
|\operatorname{Aff}(K_n)|=12^n\varphi(12^n)=\boxed{48\cdot144^{n-1}}.
\]

| Depth | Positions | Affine classes |
|---:|---:|---:|
| 1 | 12 | 48 |
| 2 | 144 | 6,912 |
| 3 | 1,728 | 995,328 |
| 4 | 20,736 | 143,327,232 |
| 5 | 248,832 | 20,639,121,408 |
| 6 | 2,985,984 | 2,972,033,482,752 |

Reduction \(G_{n+1}\to G_n\) is a surjective group homomorphism. Each lower-depth pair \((a,b)\) has exactly 144 lifts:

\[
a'=a+u12^n,\quad b'=b+v12^n,\qquad 0\le u,v<12.
\]

All lifted multipliers remain units since they are coprime to both 2 and 3. The lift is not uniquely specified by reduction. Store the selected pair of lift digits at every depth. The base oriented frame plus all lift digits represents the full affine operation; two signs alone do not represent every higher-depth multiplier.

Local triangle and square steps \(12^n/3\) and \(12^n/4\) have orders 3 and 4. The embedding \(\iota_n(k)=12^{n-1}k\) is additive (not a unital ring embedding). It preserves local harmonic order and is not the modular reduction map. Ordered address paths retain depth and leading zeros; most-significant-digit prefixes are not the same as modular reduction.

The full-depth observations f(0), f(3), f(4) recover a and b modulo \(12^n\). Using the embedded local vertices instead recovers a modulo 12 and the full anchor b. These recursive results are mathematical derivations and reference checks; the requested Lean modules target n = 1.

## VI. Higher-order carriers

### VI.1. Fulgurite (0/6)

`FulguriteSAT.lean` defines the false/true anchors (0,6). NOT is H19, with parameters (1,6). AND is guarded selection: `if x = 6 then y else 0`; OR is `if x = 6 then 6 else y`. The theorem `fulgurite_meet_not_affine` excludes any affine arithmetic expression Ax + By + C for conjunction on these inputs. Formula evaluation and rewrites require typed circuits; double negation is an affine composition. The source's satisfiability equivalence is not a search-space reduction or a claim about fixed-registerStep reachability.

### VI.2. Phase Alignment (0/1)

`PhaseAlignmentBridge.lean` gives \(\neg x=1-x\), \(x\land y=xy\), \(x\lor y=x+y-xy\), restricted to {0,1}. NOT has parameters (11,1). The other operations are polynomial operations on two inputs. The restricted bijection to Fulgurite is x ↦ 6x, inverse 0 ↦ 0 and 6 ↦ 1; it is not a globally invertible ring-affine transformation. Alignment equality alone is not AND; the source gives an anchored-sum test and an explicit negative theorem for unanchored equality.

### VI.3. ExactKey and register products

Alien Math Decoded I, `F2_12_closure.lean`, establishes the 12-bit carrier. Alien Math Decoded II specializes the existing `ExactKey` as

```lean
abbrev KeyMetadata := Fin 3
abbrev KeyBinary := Fin 2 → ZMod 2
abbrev KeyComplement := ZMod 12 → ZMod 2
abbrev RepresentedKey := ExactKey KeyMetadata KeyBinary KeyComplement
```

Thus \(Q=\operatorname{Fin}(3)\times(\mathbb F_2)^2\times(\mathbb F_2)^{12}\) has \(3\cdot4\cdot4096=49,152\) elements and r registers have \(49,152^r\) states. The four-element binary intercept is not the cyclic group \(\mathbb Z_4\). The affine action on binary configurations is \((g\cdot\sigma)(k)=\sigma(g^{-1}(k))\), preserving Hamming weight, Boolean set operations and antipodal closure. The full mask action on all 12-bit configurations is faithful; the restricted antipodally closed mask action need not be faithful (T6 acts trivially).

The source's `registerCycle` and `registerStep` retain their existing meanings. Their one-hot phase projection advances by H14; phase regularity is an explicit premise, and exact key equality is stronger than relative phase equality.

## VII. Architectural wiring contracts

One Geometric Kernel/RMS arithmetic substrate supplies canonical affine execution. The typed Recursiverse layer admits additional carriers, and Labyrinth preserves source, semantic and trajectory identities. No parallel kernel is introduced.

**Interface 01 — StationGrammar → kernel**

`compileStation : StationExpr → AffineStationParameter` and `stationMeaning : StationExpr → Equiv.Perm (ZMod 12)` are existing definitions. `station_compile_correct` establishes semantic parity. `normalizeStation`, `sameStationMeaning` and the 48-class theorem supply canonical normalization and equivalence.

Contract: `KernelEval(compileStation(e), k) = stationMeaning(e)(k)`. Use `execute_affine(depth, a, b, coordinate) → Coordinate`, checking units and bounds. Conserve the source AST and witnesses independently. Depth 1 consumes existing `AffineStationParameter`; higher depth carries the selected lifts (Section V).

**Interface 02 — HM48 → StationGrammar**

H13–H24 map to `.shift`; H01–H12 to positional records, CRT decomposition, J and R; M01–M12 to `Orbit3(.shift 4, anchor)`; M13–M24 to `Orbit4(.shift 3, anchor)`. The exact `compileFrame`/`decompileFrame` inverse interface extends the geometric representations, not the historical operator IDs. `expressionFromParameter (compileFrame f)` yields the corresponding StationExpr. At depth 1 this is an exact semantic bridge.

**Interface 03 — Recursiverse typed IR**

```text
NativeType = Coordinate(depth) | AffineOperation(depth) | PositionalRecord(depth)
           | Triangle(depth) | Square(depth) | OrientedFrame(baseDepth=1)
           | AffineLift(depth) | ConstraintMask(depth) | Boolean01 | Boolean06
           | RepresentedKey | RegisterProduct(count) | Relation | Proof
           | Program(input_type, output_type)
NativeExpr = Affine | Compose | Invert | Position | TriangleOrbit | SquareOrbit
           | OrientedJigsaw | Intersect | Lift | Reduce | RegisterCycle
           | RegisterTranslate | BooleanNegation | BooleanMeet | BooleanJoin
           | Encode | Decode | Branch | Iterate | Assert
```

`Compose` is typed composition (A→B, B→C)→(A→C). `Invert` requires an equivalence witness; a non-injective projection or Boolean meet cannot be inverted as a unary affine map. Bind these constructors to existing dispatcher implementations instead of reimplementing them. The IR declarations above are adapter requirements, not claims of an installed runtime ABI.

**Interface 04 — Labyrinth**

Maintain source expression identity, mathematical semantic identity and execution trajectory identity independently. `T3 ∘ T9 = T0` is a semantic equivalence, not identity of source syntax or authorized event history. `NativeProgramObject` retains original expression, typed expression, canonical semantics, depth, lift, trajectory, reconstruction witness and authority. For full register serialization use the existing `register_decode_encode` and `register_encoding_injective` proofs. `KeyMaskCodec` below is a new, independently named carrier codec, not the station CLI codec.

## VIII. Proof-bearing Clearing/Alignment admission

Let \(s=(X,C_{AW},C_{FE},\Omega,L,A)\) carry typed state, separate constraint histories, common anchor, append-only ledger and authority. Let \(t=(p,\tau,\alpha,w)\) be the typed operation, target, authority reference and witness.

\[
\boxed{\operatorname{Admitted}(s,t)\iff\operatorname{Valid}(s,t)\land\operatorname{Authorized}(s,t)}.
\]

`Valid` conjuncts: well-typed, semantic correctness, required invariants, anchor compatibility, viability, witness validity. This factors the established separate viability requirement into Valid for this two-predicate interface. `Authorized` conjuncts: actor, scope, jurisdiction, dependency readiness, objective congruence, accomplishment conservation. The caller supplies evidence-based, decidable predicates for runtime execution; the formal module supplies a generic indexed boundary, not a universal authorization oracle.

| Valid | Authorized | Admission |
|---|---|---|
| true | true | admit |
| true | false | reject authorization |
| false | true | reject validity |
| false | false | reject both |

Mandatory invariants by carrier: affine unit and composition; positional CRT round trip; triangle/square orbit orders; frame round trips; Boolean closure; register law; typed codec conservation; lift reduction; observable equivalence for optimization. A score cannot override a mandatory failed predicate.

**Lean binding:** `GeometricAdmission.lean` defines `Admitted`, `AdmissionWitness`, `admission_sound`, `admission_complete`, `admitted_iff`, negative rejection theorems, `decideAdmission` with explicit decidability, and `executeAdmitted`. The witness indexes the exact state and transition. Lean Prop proofs are erased at runtime; the actual runtime must verify authority/evidence and bind the admission result to state/version, transition, and governing instrument before committing effects. Transporting admission requires both `Valid` and `Authorized` equivalences; mathematical frame equivariance alone cannot confer authority.

## IX. KeyMaskCodec and Clearing–Alignment equivariance

Let

\[
\mathcal M=\{C\subseteq K\mid\forall k\in K,\ k\in C\iff k+6\in C\}.
\]

The antipodal pairs are \(\{i,i+6\}\), i = 0,…,5. Each mask has six independent membership bits, so \(|\mathcal M|=2^6=64\). The Lean executable `Mask` subtype uses binary membership functions with equal antipodal bits; `ClosedMaskSet` is the literal set formulation, and `closedMaskSetEquiv` establishes equivalence. `maskEquivBits` establishes the six-bit representation and cardinality. `maskAct` pushes membership forward by the inverse affine permutation; `maskAct_set` identifies it with the actual image of the set. Since gJ = Jg, the image is again antipodally closed.

### IX.1. Constraint accumulation (corrected)

For a closed input constraint π, maintain the histories independently:

\[
C'_{AW}=C_{AW}\cap\pi,\qquad C'_{FE}=C_{FE}\cap\pi,\qquad S'=C'_{AW}\cap C'_{FE}.
\]

\[
\boxed{g[S']=g[C'_{AW}]\cap g[C'_{FE}]}.
\]

Moreover, \(g[C'_{AW}]=g[C_{AW}]\cap g[\pi]\), and likewise for FE. The same frame transformation must carry the input constraint, anchor, and applicable predicates. In particular, the operation may not change the governing objective by silently changing reference frames. The two histories remain distinct even if they currently yield the same intersection. Empty intersection is a conflict, not permission to invent a coordinate.

`maskAct_meet`, `frameTransport_accumulate`, `frame_transport_equivariance`, and `coupled_intersection_transport` encode the commutative relationships. The Lean `accumulate` operation retains station and both histories, and `effectiveMask` computes their intersection.

### IX.2. Exact 49,152-state carrier equivalence

\[
\mathcal S=K\times\mathcal M\times\mathcal M,\quad |\mathcal S|=12\cdot64^2=49,152.
\]

The six bits from AW and six bits from FE form a twelve-bit vector. The station coordinate is bijective to modality m and two binary digits encoding elemental e. Therefore

\[
\boxed{\mathcal S\cong\operatorname{Fin}(3)\times(\mathbb F_2)^2\times(\mathbb F_2)^{12}}.
\]

This is an exact set/typed-carrier equivalence. It neither identifies ZMod 4 addition with two-bit XOR nor identifies Clearing–Alignment dynamics with legacy registerStep dynamics. Existing `RepresentedKey` fields are reused without redefining or overwriting them.

### IX.3. KeyMaskCodec — exact inverse and transition transport (corrected)

For i = 0,…,5 let \(u_i=\mathbf1_{i\in C_{AW}}\), \(v_i=\mathbf1_{i\in C_{FE}}\); set \(\sigma=(u_0,\dots,u_5,v_0,\dots,v_5)\). Let \(e=k\bmod4\), \(m=k\bmod3\), \(b_0=e\bmod2\), \(b_1=\lfloor e/2\rfloor\). Define

\[
\operatorname{encodeKeyMask}(k,C_{AW},C_{FE})=(m,(b_0,b_1),\sigma).
\]

The inverse computes \(e=b_0+2b_1\), \(k=9e+4m\pmod{12}\), \(C_{AW}=\bigcup_{u_i=1}\{i,i+6\}\), \(C_{FE}=\bigcup_{v_i=1}\{i,i+6\}\). The resulting functions are `encodeKeyMask` and `decodeKeyMask`; their equivalence value is `keyMaskCodec`. The module is named `KeyMaskCodec.lean`. No legacy CLI function names are repurposed.

\[
\operatorname{decodeKeyMask}\circ\operatorname{encodeKeyMask}=\mathrm{id}_{\mathcal S},\qquad
\operatorname{encodeKeyMask}\circ\operatorname{decodeKeyMask}=\mathrm{id}_{Q}.
\]

For any specified transition T on S, its transported operation is

\[
\boxed{\widehat T=\operatorname{Encode}\circ T\circ\operatorname{Decode}},
\]

where Encode = encodeKeyMask and Decode = decodeKeyMask. `transportKeyMask` implements this equation; the two transport theorems prove the commuting diagram in each direction. `keyMask_accumulate_transport` specializes it to constraint accumulation. This transport applies even when T is non-invertible; it does not make T reversible.

## X. Six-layer integration

| Existing layer | Exact binding |
|---|---|
| Anchor | Canonical station, frame, inherited invariant references |
| Clearing | CRT reconstruction, mask intersection, discrepancies, validity witness |
| Alignment | Qualified frame transport, objective conservation and propagation |
| EBD / RAR / AIR | Typed discrepancy and recurrence classification, evidence-governed remedy |
| RECA / RRE | Exact codec, trajectory conservation, predecessor reconstruction |
| EDP / native kernel | Proof-bearing admission, deterministic execution, append-only evidence |

Execution: compile → qualify → authorize → execute → conserve. An admitted transition satisfies its postcondition and extends the ledger. Required receipt fields: predecessor state hash, original expression, native type, canonical affine parameters where applicable, depth, selected lift, validity witness, authority witness, trajectory, conserved invariants, resulting state hash, ledger predecessor. This connects StationGrammar, RMS, Recursiverse, Labyrinth and the six-layer governance architecture without rebuilding existing mathematical cores.

## XI. Derivation register — corrected

| ID | Result |
|---|---|
| RJM-J01.01 | Complete typed partition of the HM48 algorithms |
| RJM-J01.02 | Exact affine representation of angular operators |
| RJM-J01.03 | Affine-generated triangle and square orbit constructors |
| RJM-J01.04 | 48-affine-class ↔ 48-oriented-frame bijection |
| RJM-J01.05 | Three-point reconstruction of an affine operator |
| RJM-J01.06 | 8 × 6 CRT affine transformation matrix |
| RJM-J01.07 | Incidence versus metric preservation |
| RJM-J01.08 | Recursive affine class count = 48 × 144^(n−1); growth factor = 144 |
| RJM-J01.09 | Exactly 144 lifts at each next cyclic depth |
| RJM-J01.10 | Restricted reciprocal 0/1 ↔ 0/6 Boolean codec |
| RJM-J01.11 | Affine action on binary configurations |
| RJM-J01.12 | Affine preservation of all 64 closed masks |
| RJM-J01.13 | Clearing–Alignment intersection equivariance |
| RJM-J01.14 | Exact 49,152-state carrier equivalence |
| RJM-J01.15 | KeyMaskCodec (`encodeKeyMask` / `decodeKeyMask`) |
| RJM-J01.16 | Proof-bearing admission and differentiated authority |

## XII. Execution and verification receipt

The independent finite reference implementation `verification/check_rjm_j01.py` was executed during this handoff. `verification/reference-receipt.json` records **328,805 successful checks, zero failures** including both exhaustive 49,152-state codec round trips, 196,608 affine mask-intersection checks, and recursive CRT/lift censuses at depths 1–3. It is a Python mathematical reference result, not a Lean compiler receipt. The earlier RJM–J01 numerical check count of 228,504 was a calculated count reported as execution without an accompanying actual execution; this receipt replaces that unsupported execution claim with a reproducible run.

The local environment has neither `lean` nor `lake`, and GitHub DNS failed in the execution container. The exact repository dependency files were recovered through the connected GitHub interface. All three Lean sources are supplied as build candidates, with proof bodies and no intentional `sorry`, `admit` or newly declared axioms. **Lean elaboration and proof acceptance remain outstanding; do not mark the formal modules verified until the targeted build and axiom report pass.**

## XIII. Repository implementation handoff

### XIII.1. Source identity and dependency pins

Use the existing upstream package at [Alien-math-decoded-2, 560f0a5](https://github.com/johnstobey/Alien-math-decoded-2/tree/560f0a54011f058778d4e0d277cd3ca17152a5f9). The upstream toolchain is `leanprover/lean4:v4.14.0`; mathlib revision `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`; the upstream Atlas dependency is pinned to `2d84d17ebf849525b8ae0155cc646b6ed7a58f2e`, subdirectory `closed_ring_z12_mathlib`.

| Source | Git blob |
|---|---|
| `IndependentDuodenary/StationGrammar.lean` | `6a03b450801122d2e558b0ce59a8f988e6c84cf8` |
| `IndependentDuodenary/AffineStations.lean` | `8e4ec3625302d45796668e9fbb4666646aa5a894` |
| `IndependentDuodenary/SourceKeyRepresentation.lean` | `faea801fe63726d916b6775dc48a0bf8ea98567b` |
| `IndependentDuodenary/SourceKeys.lean` | `3df451241781aa6aba190cc3f3b5401013544e04` |

Other inherited sources: [TwelveStateStructure](https://github.com/johnstobey/Alien-math-decoded-2/blob/main/IndependentDuodenary/TwelveStateStructure.lean), [FulguriteSAT](https://github.com/johnstobey/Alien-math-decoded-2/blob/main/IndependentDuodenary/FulguriteSAT.lean), [PhaseAlignmentBridge](https://github.com/johnstobey/Alien-math-decoded-2/blob/main/examples/PhaseAlignmentBridge.lean), [RegisterDynamics](https://github.com/johnstobey/Alien-math-decoded-2/blob/main/IndependentDuodenary/RegisterDynamics.lean), [RegisterBridge](https://github.com/johnstobey/Alien-math-decoded-2/blob/main/IndependentDuodenary/RegisterBridge.lean), [F2_12_closure](https://github.com/johnstobey/alien-math-decoded/blob/main/AlienMath/F2_12_closure.lean), [Z144Resolution](https://github.com/johnstobey/alien-math-decoded/blob/main/AlienMath/Z144Resolution.lean). Baseline sources: the two attachments specified in the originating commission.

### XIII.2. Package contents and ownership

```text
RJM-J01.md
IndependentDuodenary/OrientedFrame.lean
IndependentDuodenary/KeyMaskCodec.lean
IndependentDuodenary/GeometricAdmission.lean
verification/RJMJ01Checks.lean
verification/verify-lean.sh
verification/check_rjm_j01.py
verification/reference-receipt.json
SHA256SUMS
```

The new modules use namespace `IndependentDuodenary.RJMJ01` and import the existing modules directly. Suggested publication directory in Ravenproofs: `research/GEOMETRIC_INTELLIGENCE_INNOVATION/RJM-J01/`; suggested Atlas directory: `handoff-work/RJM-J01/`. These are proposed destinations, not asserted existing source paths. Use one authoritative implementation commit in the existing IndependentDuodenary package and reference that commit in the two publication repositories. Do not create a circular Lake dependency between Atlas and the downstream package already consuming Atlas. The Atlas/Ravenproofs handoff can be committed as an archival specification plus source overlay; direct compilation is performed in the pinned IndependentDuodenary package, or via a separately pinned build fixture with the same imports.

### XIII.3. Single execution block for the repository agent

Run on the agent's machine from the extracted handoff directory. The agent must have its existing GitHub and Lean access. This creates a separate verification checkout, not a destructive change to the agent's current working tree.

```bash
set -euo pipefail
HANDOFF=$(pwd)
sha256sum -c "$HANDOFF/SHA256SUMS"
WORK=$(mktemp -d)
git clone https://github.com/johnstobey/Alien-math-decoded-2.git "$WORK/amd2"
cd "$WORK/amd2"
git checkout --detach 560f0a54011f058778d4e0d277cd3ca17152a5f9
cp "$HANDOFF"/IndependentDuodenary/*.lean IndependentDuodenary/
mkdir -p verification
cp "$HANDOFF"/verification/{RJMJ01Checks.lean,verify-lean.sh,check_rjm_j01.py} verification/
bash verification/verify-lean.sh
```

The build script checks the upstream file blobs, pinned toolchain and ancestor revision, builds exactly the three modules, runs theorem checks and negative examples, prints proof axioms, rejects `sorryAx` or placeholder-proof warnings, and reruns the independent finite reference suite. Keep any standard Lean/mathlib foundational axioms explicit in the axiom report; no new unproved custom assumptions are permitted. Do not substitute Python reference success for Lean proof acceptance.

### XIII.4. Acceptance conditions

1. `OrientedFrame.lean` compiles. Both round trips, 48-class cardinality, orientation/vertex equations, and three-point reconstruction/separation are accepted by Lean.
2. `KeyMaskCodec.lean` compiles. Both mask formulations have cardinality 64; affine image invariance and set intersection are proved; both key codec inverses and the cardinality 49,152 are accepted. Existing ExactKey fields and legacy register behavior remain untouched.
3. `GeometricAdmission.lean` compiles. Admission iff, soundness/completeness, validity and authorization negative cases, decidable gate, and full coupled-frame equivariance are accepted.
4. The targeted axiom report contains no `sorryAx` or custom unproved axiom. Record exact compiler version, source commit, file hashes, commands, exit codes and output.
5. After targeted success, import the modules from the package aggregator if required and run the existing regression/acceptance suite. Preserve established Atlas vectors and HM dispatch behavior. Bind the verified APIs to the existing runtime and gate adapters; do not claim runtime installation merely from proof compilation.
6. Commit the additive implementation and evidence in the authoritative repository. Publish the cleaned specification, source overlay and immutable implementation/verification locators to Ravenproofs and Atlas. Do not rewrite historical commits or change unrelated Linear issues. A terminal receipt must identify any remaining runtime adapter work explicitly.

**Result:** RJM reconstructs a point from complementary fibers, an affine instruction from an oriented triangle–square frame, and a coupled 49,152-state constraint representation through KeyMaskCodec. One native substrate supports reversible instruction semantics, nonlinear typed carriers and independent proof-bearing admission.
