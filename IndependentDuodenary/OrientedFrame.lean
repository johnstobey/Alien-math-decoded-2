import IndependentDuodenary.StationGrammar

/-! RJM-J01: true = forward (+1), false = reverse (-1).
The square traverses ZMod 4; the triangle traverses ZMod 3.
The orientation characters are defined on units only. -/
namespace IndependentDuodenary
namespace RJMJ01

structure OrientedFrame where
  anchor : ZMod 12
  squareForward : Bool
  triangleForward : Bool
  deriving DecidableEq

def orientationSign (forward : Bool) : ZMod 12 :=
  if forward then 1 else -1

def chi4 (a : (ZMod 12)ˣ) : Bool :=
  decide ((a : ZMod 12).val % 4 = 1)

def chi3 (a : (ZMod 12)ˣ) : Bool :=
  decide ((a : ZMod 12).val % 3 = 1)

private def unitFive : (ZMod 12)ˣ := ⟨5, 5, by decide, by decide⟩
private def unitSeven : (ZMod 12)ˣ := ⟨7, 7, by decide, by decide⟩

def orientationMultiplier : Bool → Bool → (ZMod 12)ˣ
  | true, true => 1
  | true, false => unitFive
  | false, true => unitSeven
  | false, false => -1

theorem orientation_multiplier_crt : ∀ (s t : Bool),
    (orientationMultiplier s t : ZMod 12) =
      9 * orientationSign s + 4 * orientationSign t := by decide

theorem orientation_multiplier_chi : ∀ a : (ZMod 12)ˣ,
    orientationMultiplier (chi4 a) (chi3 a) = a := by decide

theorem chi_orientation_multiplier : ∀ (s t : Bool),
    chi4 (orientationMultiplier s t) = s ∧
    chi3 (orientationMultiplier s t) = t := by decide

def compileFrame (f : OrientedFrame) : AffineStationParameter :=
  (orientationMultiplier f.squareForward f.triangleForward, f.anchor)

def decompileFrame (p : AffineStationParameter) : OrientedFrame :=
  ⟨p.2, chi4 p.1, chi3 p.1⟩

@[simp] theorem compileFrame_decompileFrame (p : AffineStationParameter) :
    compileFrame (decompileFrame p) = p := by
  rcases p with ⟨a, b⟩
  exact Prod.ext (orientation_multiplier_chi a) rfl

@[simp] theorem decompileFrame_compileFrame (f : OrientedFrame) :
    decompileFrame (compileFrame f) = f := by
  rcases f with ⟨k, s, t⟩
  rcases chi_orientation_multiplier s t with ⟨hs, ht⟩
  change OrientedFrame.mk k (chi4 (orientationMultiplier s t))
    (chi3 (orientationMultiplier s t)) = OrientedFrame.mk k s t
  rw [hs, ht]

def frameEquiv : OrientedFrame ≃ AffineStationParameter where
  toFun := compileFrame
  invFun := decompileFrame
  left_inv := decompileFrame_compileFrame
  right_inv := compileFrame_decompileFrame

theorem oriented_frame_card : Nat.card OrientedFrame = 48 := by
  rw [Nat.card_congr frameEquiv, Nat.card_eq_fintype_card,
    affine_station_parameter_card]

def squareVertex (f : OrientedFrame) (i : Fin 4) : ZMod 12 :=
  f.anchor + 3 * orientationSign f.squareForward * (i.val : ZMod 12)

def triangleVertex (f : OrientedFrame) (i : Fin 3) : ZMod 12 :=
  f.anchor + 4 * orientationSign f.triangleForward * (i.val : ZMod 12)

theorem square_multiplier : ∀ (s t : Bool),
    (orientationMultiplier s t : ZMod 12) * 3 = 3 * orientationSign s := by decide

theorem triangle_multiplier : ∀ (s t : Bool),
    (orientationMultiplier s t : ZMod 12) * 4 = 4 * orientationSign t := by decide

theorem squareVertex_correct (f : OrientedFrame) (i : Fin 4) :
    squareVertex f i = affineStationApply (compileFrame f) (3 * (i.val : ZMod 12)) := by
  change f.anchor + 3 * orientationSign f.squareForward * (i.val : ZMod 12) =
    (orientationMultiplier f.squareForward f.triangleForward : ZMod 12) *
      (3 * (i.val : ZMod 12)) + f.anchor
  rw [← mul_assoc, square_multiplier]
  ring

theorem triangleVertex_correct (f : OrientedFrame) (i : Fin 3) :
    triangleVertex f i = affineStationApply (compileFrame f) (4 * (i.val : ZMod 12)) := by
  change f.anchor + 4 * orientationSign f.triangleForward * (i.val : ZMod 12) =
    (orientationMultiplier f.squareForward f.triangleForward : ZMod 12) *
      (4 * (i.val : ZMod 12)) + f.anchor
  rw [← mul_assoc, triangle_multiplier]
  ring

theorem affine_three_point_reconstruction (p : AffineStationParameter) :
    (p.1 : ZMod 12) = affineStationApply p 4 - affineStationApply p 3 ∧
    p.2 = affineStationApply p 0 := by
  constructor
  · unfold affineStationApply
    ring
  · simp [affineStationApply]

theorem station_three_point_reconstruction (e : StationExpr) :
    ((compileStation e).1 : ZMod 12) = stationMeaning e 4 - stationMeaning e 3 ∧
    (compileStation e).2 = stationMeaning e 0 := by
  rw [← station_compile_correct e]
  exact affine_three_point_reconstruction (compileStation e)

theorem affine_three_points_separate (p q : AffineStationParameter)
    (h0 : affineStationApply p 0 = affineStationApply q 0)
    (h3 : affineStationApply p 3 = affineStationApply q 3)
    (h4 : affineStationApply p 4 = affineStationApply q 4) : p = q := by
  apply Prod.ext
  · apply Units.ext
    rw [(affine_three_point_reconstruction p).1,
      (affine_three_point_reconstruction q).1, h3, h4]
  · rw [(affine_three_point_reconstruction p).2,
      (affine_three_point_reconstruction q).2, h0]

end RJMJ01
end IndependentDuodenary
