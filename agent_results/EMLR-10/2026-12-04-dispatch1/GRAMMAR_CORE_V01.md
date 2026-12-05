# EMLR-10 Recursiverse Core grammar v0.1

## Scope and typing

This first slice defines an explicit-frame language of scalar register
computations over `ZMod 144`. A frame currently names one scalar register. A
program is the pair of a frame and one term. The term denotation has type
`ZMod 144 → ZMod 144`; therefore each well-formed program denotes one
computation on that register. Multi-register frames, parser text, temporal and
course operators, and a verified embedding of `ZMod 12` actions into
`ZMod 144` remain open.

## Abstract syntax

```text
frame ::= register-name
term  ::= id
        | add(z144)
        | mul(z144)
        | compose(term, term)       -- compose(outer, inner): inner first
        | apply(term, z144)         -- evaluate term at explicit argument
program ::= frame ":" term
```

`z144` is a residue in `ZMod 144`, not an unbounded natural number. `apply`
denotes the term at its argument and retains the endomorphism result type.

## WF judgment

`WF frame term` is inductively derivable by one rule per syntax constructor.
Composition requires both children to be well formed at the same frame;
application requires its function term to be well formed at the same frame.
The frame is explicit in `Program`, including for the identity term.

## Denotation

* `id` denotes `x ↦ x`.
* `add k` denotes `x ↦ x + k` in the kernel `ZMod 144` ring.
* `mul k` denotes `x ↦ x * k` in that ring.
* `compose(outer, inner)` denotes `x ↦ denote outer (denote inner x)`.
* `apply(fn, x)` denotes the constant endomorphism `_ ↦ denote fn x`: the
  function term is evaluated at the explicit argument `x` and the runtime
  register is discarded, so the arm keeps the `ZMod 144 → ZMod 144` result
  type. (Landing-2 fix: the original bullet read `denote fn x`, which is a
  value, not an endomorphism; the compiled definition and this text now agree.)

The existing verified 12-state syntax is `IndependentDuodenary.StationExpr`
with semantics `IndependentDuodenary.stationMeaning` in
`IndependentDuodenary/StationGrammar.lean`. Reflection and antipode are
referenced through `stationMeaning .reflect` / `reflectStation` and
`antipode` in `IndependentDuodenary/TwelveStateStructure.lean`; no theorem in
this slice identifies that `ZMod 12` language with the `ZMod 144` scalar
language. The exact available parity evidence is recorded with the build and
axiom status in the execution receipt.
