import IndependentDuodenary.KeyMaskCodec

namespace IndependentDuodenary
namespace RJMJ01
namespace GeometricAdmission

variable {State Transition : Type*}

def Admitted (Valid Authorized : State → Transition → Prop)
    (s : State) (t : Transition) : Prop := Valid s t ∧ Authorized s t

structure AdmissionWitness (Valid Authorized : State → Transition → Prop)
    (s : State) (t : Transition) : Prop where
  validity : Valid s t
  authority : Authorized s t

theorem admission_sound {Valid Authorized : State → Transition → Prop}
    {s : State} {t : Transition} (w : AdmissionWitness Valid Authorized s t) :
    Admitted Valid Authorized s t := ⟨w.validity, w.authority⟩

theorem admission_complete {Valid Authorized : State → Transition → Prop}
    {s : State} {t : Transition} (h : Admitted Valid Authorized s t) :
    AdmissionWitness Valid Authorized s t := ⟨h.1, h.2⟩

theorem admitted_iff (Valid Authorized : State → Transition → Prop) (s : State) (t : Transition) :
    Admitted Valid Authorized s t ↔ Valid s t ∧ Authorized s t := Iff.rfl

theorem reject_invalid {Valid Authorized : State → Transition → Prop}
    {s : State} {t : Transition} (h : ¬ Valid s t) :
    ¬ Admitted Valid Authorized s t := fun w => h w.1

theorem reject_unauthorized {Valid Authorized : State → Transition → Prop}
    {s : State} {t : Transition} (h : ¬ Authorized s t) :
    ¬ Admitted Valid Authorized s t := fun w => h w.2

def decideAdmission (Valid Authorized : State → Transition → Prop)
    (s : State) (t : Transition) [Decidable (Valid s t)] [Decidable (Authorized s t)] : Bool :=
  decide (Valid s t ∧ Authorized s t)

theorem decideAdmission_correct (Valid Authorized : State → Transition → Prop)
    (s : State) (t : Transition) [Decidable (Valid s t)] [Decidable (Authorized s t)] :
    decideAdmission Valid Authorized s t = true ↔ Admitted Valid Authorized s t := by
  simp [decideAdmission, Admitted]

theorem admission_transport
    {Valid Authorized : State → Transition → Prop} {s s' : State} {t t' : Transition}
    (hv : Valid s t ↔ Valid s' t') (ha : Authorized s t ↔ Authorized s' t') :
    Admitted Valid Authorized s t ↔ Admitted Valid Authorized s' t' := by
  simp only [Admitted, hv, ha]

def executeAdmitted {Valid Authorized : State → Transition → Prop}
    (execute : (s : State) → (t : Transition) → AdmissionWitness Valid Authorized s t → State)
    (s : State) (t : Transition) (w : AdmissionWitness Valid Authorized s t) : State :=
  execute s t w

def accumulate (s : CoupledMaskState) (pi : Mask) : CoupledMaskState :=
  (s.1, maskMeet s.2.1 pi, maskMeet s.2.2 pi)

def effectiveMask (s : CoupledMaskState) : Mask := maskMeet s.2.1 s.2.2

def frameTransport (p : AffineStationParameter) (s : CoupledMaskState) : CoupledMaskState :=
  (affineStationApply p s.1, maskAct p s.2.1, maskAct p s.2.2)

theorem frameTransport_accumulate (p : AffineStationParameter) (s : CoupledMaskState) (pi : Mask) :
    frameTransport p (accumulate s pi) =
      accumulate (frameTransport p s) (maskAct p pi) := by
  rcases s with ⟨k, aw, fe⟩
  simp only [frameTransport, accumulate, maskAct_meet]

theorem effectiveMask_frameTransport (p : AffineStationParameter) (s : CoupledMaskState) :
    maskAct p (effectiveMask s) = effectiveMask (frameTransport p s) := by
  rcases s with ⟨k, aw, fe⟩
  exact maskAct_meet p aw fe

theorem frame_transport_equivariance (p : AffineStationParameter) (aw fe pi : Mask) :
    maskAct p (maskMeet (maskMeet aw pi) (maskMeet fe pi)) =
      maskMeet (maskAct p (maskMeet aw pi)) (maskAct p (maskMeet fe pi)) :=
  maskAct_meet p _ _

theorem coupled_intersection_transport (p : AffineStationParameter)
    (s : CoupledMaskState) (pi : Mask) :
    maskAct p (effectiveMask (accumulate s pi)) =
      effectiveMask (accumulate (frameTransport p s) (maskAct p pi)) := by
  rw [effectiveMask_frameTransport, frameTransport_accumulate]

theorem keyMask_accumulate_transport (s : CoupledMaskState) (pi : Mask) :
    transportKeyMask (fun x => accumulate x pi) (encodeKeyMask s) =
      encodeKeyMask (accumulate s pi) := transportKeyMask_encode _ _

end GeometricAdmission
end RJMJ01
end IndependentDuodenary
