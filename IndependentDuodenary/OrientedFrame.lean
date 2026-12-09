/-
RJM–J01 §I, §III, §IV.1: affine maps on K = Z/12Z and the oriented
triangle–square frame bijection (48 affine classes ↔ 48 oriented frames).

Core Lean 4 only. No Mathlib import. Station ring K is `Fin 12`.
Namespace: IndependentDuodenary.RJMJ01.
-/

namespace IndependentDuodenary.RJMJ01

/-- The station ring Z/12Z. -/
abbrev K := Fin 12

/-- Core-only bijection (Mathlib's `Equiv` is not available in this module). -/
structure RJMEquiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Unit multipliers of Z/12Z: residues coprime to 12. -/
def isUnit (a : K) : Bool :=
  a.val == 1 || a.val == 5 || a.val == 7 || a.val == 11

/-- Affine map f_{a,b}(k) = a·k + b (mod 12). -/
def affApply (a b k : K) : K := a * k + b

/-- Sign of an orientation code: true ↦ +1, false ↦ −1 (= 11). -/
def orientationSign (e : Bool) : K := if e then 1 else 11

/-- χ₄(a): true (= +1) iff a ≡ 1 (mod 4). Meaningful on units only. -/
def chi4 (a : K) : Bool := a.val % 4 == 1

/-- χ₃(a): true (= +1) iff a ≡ 1 (mod 3). Meaningful on units only. -/
def chi3 (a : K) : Bool := a.val % 3 == 1

/-- Oriented frame: anchor k, square orientation ε₄, triangle orientation ε₃. -/
abbrev Frame := K × Bool × Bool

/-- Triangle A_{k,ε₃} = (k, k+4ε₃, k+8ε₃). -/
def triangleVerts (k : K) (e3 : Bool) : List K :=
  [k, k + 4 * orientationSign e3, k + 8 * orientationSign e3]

/-- Square B_{k,ε₄} = (k, k+3ε₄, k+6ε₄, k+9ε₄). -/
def squareVerts (k : K) (e4 : Bool) : List K :=
  [k, k + 3 * orientationSign e4, k + 6 * orientationSign e4,
    k + 9 * orientationSign e4]

/-- Reference triangle A_0 and square B_0 of the identity frame. -/
def refTriangle : List K := [0, 4, 8]
def refSquare : List K := [0, 3, 6, 9]

/-- Forward map: affine (a,b) ↦ frame (b, χ₄(a), χ₃(a)). -/
def compileFrame (p : K × K) : Frame := (p.2, chi4 p.1, chi3 p.1)

/-- Inverse map: frame (k, ε₄, ε₃) ↦ affine (a,b), a = 9ε₄ + 4ε₃ (mod 12), b = k. -/
def decompileFrame (f : Frame) : K × K :=
  (9 * orientationSign f.2.1 + 4 * orientationSign f.2.2, f.1)

/-- The four unit multipliers, in list form. -/
def units : List K := [1, 5, 7, 11]

/-- All station residues, in list form. -/
def allK : List K := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- All 48 unit-multiplier affine pairs (a,b), as a list. -/
def unitAffs : List (K × K) :=
  (units.map (fun a => allK.map (fun b => (a, b)))).flatten

/-- All 48 oriented frames (k, ε₄, ε₃), as a list. -/
def allFrames : List Frame :=
  (allK.map (fun k =>
    ([false, true].map (fun e4 =>
      [false, true].map (fun e3 => (k, e4, e3)))).flatten)).flatten

/-! ### Sign reconstruction and round trips (§III) -/

/-- a ≡ 9χ₄(a) + 4χ₃(a) (mod 12) for every unit a. -/
theorem unit_sign_reconstruction : ∀ a : K, isUnit a = true →
    a = 9 * orientationSign (chi4 a) + 4 * orientationSign (chi3 a) := by
  decide

/-- Frame round trip, affine side: decompile ∘ compile = id on unit affine pairs. -/
theorem decompile_compile : ∀ a b : K, isUnit a = true →
    decompileFrame (compileFrame (a, b)) = (a, b) := by
  decide

/-- Frame round trip, frame side: compile ∘ decompile = id on all frames. -/
theorem compile_decompile : ∀ k : K, ∀ e4 e3 : Bool,
    compileFrame (decompileFrame (k, e4, e3)) = (k, e4, e3) := by
  decide

/-- Decompiled pairs always carry a unit multiplier. -/
theorem decompile_unit : ∀ k : K, ∀ e4 e3 : Bool,
    isUnit (decompileFrame (k, e4, e3)).1 = true := by
  decide

/-- The unit-multiplier affine pairs as a subtype. -/
def UnitAff := {p : K × K // isUnit p.1 = true}

/-- The exact 48-to-48 bijection: affine classes ↔ oriented frames. -/
def frameEquiv : RJMEquiv UnitAff Frame where
  toFun p := compileFrame p.1
  invFun f := ⟨decompileFrame f, by
    obtain ⟨k, e4, e3⟩ := f
    exact decompile_unit k e4 e3⟩
  left_inv := by
    intro p
    obtain ⟨⟨a, b⟩, h⟩ := p
    exact Subtype.ext (decompile_compile a b h)
  right_inv := by
    intro f
    obtain ⟨k, e4, e3⟩ := f
    exact compile_decompile k e4 e3

/-- Cardinality: 48 oriented frames and 48 unit affine pairs, both duplicate-free. -/
theorem oriented_frame_card :
    allFrames.length = 48 ∧ allFrames.Nodup ∧ unitAffs.length = 48 ∧ unitAffs.Nodup := by
  decide

/-! ### Polygon vertex correctness (§III) -/

/-- The affine image of the reference triangle is the oriented triangle of the frame. -/
theorem triangle_vertices_correct : ∀ a b : K, isUnit a = true →
    refTriangle.map (affApply a b) = triangleVerts b (chi3 a) := by
  decide

/-- The affine image of the reference square is the oriented square of the frame. -/
theorem square_vertices_correct : ∀ a b : K, isUnit a = true →
    refSquare.map (affApply a b) = squareVerts b (chi4 a) := by
  decide

/-! ### Three-point reconstruction (§III) -/

/-- Three observations f(0), f(3), f(4) recover a = f(4) − f(3) and b = f(0). -/
theorem station_three_point_reconstruction : ∀ a b : K, isUnit a = true →
    affApply a b 4 - affApply a b 3 = a ∧ affApply a b 0 = b := by
  decide

/-- The three observations separate unit affine maps. -/
theorem affine_three_points_separate : ∀ a b a' b' : K,
    isUnit a = true → isUnit a' = true →
    affApply a b 0 = affApply a' b' 0 →
    affApply a b 3 = affApply a' b' 3 →
    affApply a b 4 = affApply a' b' 4 →
    a = a' ∧ b = b' := by
  decide

end IndependentDuodenary.RJMJ01
