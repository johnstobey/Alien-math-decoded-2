/-
RJM–J01 §VIII: proof-bearing Clearing/Alignment admission.

    Admitted(s,t) ⇔ Valid(s,t) ∧ Authorized(s,t)

Generic and indexed by the state and transition types. Mathematical validity and
authorization are independent predicates; a proof of one never supplies the other.
Core Lean 4 only. No Mathlib import.
Namespace: IndependentDuodenary.RJMJ01.
-/

namespace IndependentDuodenary.RJMJ01

section Admission

variable {S T : Type}

/-- Admission: mathematical validity conjoined with authorization. -/
def Admitted (valid authorized : S → T → Prop) (s : S) (t : T) : Prop :=
  valid s t ∧ authorized s t

/-- Proof-bearing witness, indexed by the exact state s and transition t. -/
structure AdmissionWitness (valid authorized : S → T → Prop) (s : S) (t : T) : Type where
  isValid : valid s t
  isAuthorized : authorized s t

/-- Soundness: a witness yields admission. -/
theorem admission_sound {valid authorized : S → T → Prop} {s : S} {t : T}
    (w : AdmissionWitness valid authorized s t) : Admitted valid authorized s t :=
  ⟨w.isValid, w.isAuthorized⟩

/-- Completeness: admission yields a witness. -/
def admission_witness_of {valid authorized : S → T → Prop} {s : S} {t : T}
    (h : Admitted valid authorized s t) : AdmissionWitness valid authorized s t :=
  ⟨h.1, h.2⟩

theorem admission_complete {valid authorized : S → T → Prop} {s : S} {t : T}
    (h : Admitted valid authorized s t) : Nonempty (AdmissionWitness valid authorized s t) :=
  ⟨admission_witness_of h⟩

/-- Admission is exactly the existence of a witness. -/
theorem admitted_iff (valid authorized : S → T → Prop) (s : S) (t : T) :
    Admitted valid authorized s t ↔ Nonempty (AdmissionWitness valid authorized s t) :=
  ⟨admission_complete, fun ⟨w⟩ => admission_sound w⟩

/-- Negative control: invalid transitions are rejected even if authorized. -/
theorem reject_invalid {valid authorized : S → T → Prop} {s : S} {t : T}
    (h : ¬ valid s t) : ¬ Admitted valid authorized s t :=
  fun hA => h hA.1

/-- Negative control: unauthorized transitions are rejected even if valid. -/
theorem reject_unauthorized {valid authorized : S → T → Prop} {s : S} {t : T}
    (h : ¬ authorized s t) : ¬ Admitted valid authorized s t :=
  fun hA => h hA.2

/-- Decidable admission, given decidable validity and authorization. -/
instance admittedDecidable (valid authorized : S → T → Prop) (s : S) (t : T)
    [Decidable (valid s t)] [Decidable (authorized s t)] :
    Decidable (Admitted valid authorized s t) :=
  inferInstanceAs (Decidable (valid s t ∧ authorized s t))

/-- Execution gate: commit `step s t` only when admitted; otherwise no state change. -/
def executeAdmitted (valid authorized : S → T → Prop) (step : S → T → S) (s : S) (t : T)
    [Decidable (Admitted valid authorized s t)] : Option S :=
  if Admitted valid authorized s t then some (step s t) else none

/-- A rejected transition commits nothing. -/
theorem execute_rejected {valid authorized : S → T → Prop} (step : S → T → S) (s : S) (t : T)
    [Decidable (Admitted valid authorized s t)] (h : ¬ Admitted valid authorized s t) :
    executeAdmitted valid authorized step s t = none := by
  unfold executeAdmitted
  exact if_neg h

/-- An admitted transition commits exactly `step s t`. -/
theorem execute_admitted {valid authorized : S → T → Prop} (step : S → T → S) (s : S) (t : T)
    [Decidable (Admitted valid authorized s t)] (h : Admitted valid authorized s t) :
    executeAdmitted valid authorized step s t = some (step s t) := by
  unfold executeAdmitted
  exact if_pos h

/-- Admission transports along equivalences of both predicates (frame-transport admission). -/
theorem admission_transport {S' T' : Type}
    (valid authorized : S → T → Prop) (valid' authorized' : S' → T' → Prop)
    (φ : S → S') (ψ : T → T')
    (hv : ∀ s t, valid s t ↔ valid' (φ s) (ψ t))
    (ha : ∀ s t, authorized s t ↔ authorized' (φ s) (ψ t))
    (s : S) (t : T) :
    Admitted valid authorized s t ↔ Admitted valid' authorized' (φ s) (ψ t) := by
  unfold Admitted
  rw [hv s t, ha s t]

end Admission

/-! ### Concrete negative controls -/

namespace Controls

/-- Toy validity: odd states. -/
def validOdd (n : Nat) (_ : Unit) : Prop := n % 2 = 1

/-- Toy authorization: bounded states. -/
def authBounded (n : Nat) (_ : Unit) : Prop := n < 10

instance (n : Nat) (u : Unit) : Decidable (validOdd n u) := by
  unfold validOdd; infer_instance

instance (n : Nat) (u : Unit) : Decidable (authBounded n u) := by
  unfold authBounded; infer_instance

/-- Valid and authorized: admitted. -/
example : Admitted validOdd authBounded 3 () := by
  unfold Admitted validOdd authBounded
  exact ⟨by decide, by decide⟩

/-- Valid but unauthorized: rejected. -/
example : ¬ Admitted validOdd authBounded 11 () :=
  reject_unauthorized (by unfold authBounded; decide)

/-- Authorized but invalid: rejected. -/
example : ¬ Admitted validOdd authBounded 4 () :=
  reject_invalid (by unfold validOdd; decide)

end Controls

end IndependentDuodenary.RJMJ01
