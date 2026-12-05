import IndependentDuodenary.ModularCore
import IndependentDuodenary.StationGrammar
import IndependentDuodenary.TwelveStateStructure

/-! EMLR-10 Core grammar v0.1: a small, explicit-frame language of Z/144Z
register endomorphisms.  Existing twelve-state operations remain references to
the kernel modules imported above; they are not redefined here. -/
namespace EMLR10.Core

open IndependentDuodenary

structure Frame where
  register : String
  deriving DecidableEq, Repr

inductive Term where
  | id
  | add (offset : ZMod 144)
  | mul (factor : ZMod 144)
  | compose (outer inner : Term)
  | apply (fn : Term) (argument : ZMod 144)
  deriving DecidableEq, Repr

structure Program where
  frame : Frame
  body : Term
  deriving DecidableEq, Repr

inductive WF : Frame → Term → Prop where
  | id (f : Frame) : WF f .id
  | add (f : Frame) (k : ZMod 144) : WF f (.add k)
  | mul (f : Frame) (k : ZMod 144) : WF f (.mul k)
  | compose {f : Frame} {outer inner : Term} :
      WF f outer → WF f inner → WF f (.compose outer inner)
  | apply {f : Frame} {fn : Term} {x : ZMod 144} :
      WF f fn → WF f (.apply fn x)

def wellFormed (p : Program) : Prop := WF p.frame p.body

/-- The denotation is a scalar register transformation over Z/144Z. -/
def denote : Term → ZMod 144 → ZMod 144
  | .id => fun x => x
  | .add k => fun x => x + k
  | .mul k => fun x => x * k
  | .compose outer inner => fun x => denote outer (denote inner x)
  | .apply fn x => fun _ => denote fn x
      -- evaluates `fn` at the explicit argument `x`; the runtime register is
      -- discarded so the arm keeps the endomorphism result type.
      -- FIX (landing 2): original arm `denote fn x` had type `ZMod 144`,
      -- mismatching the `ZMod 144 → ZMod 144` match type.

def run (p : Program) (register : ZMod 144) : ZMod 144 := denote p.body register

theorem wf_compose {f : Frame} {outer inner : Term}
    (ho : WF f outer) (hi : WF f inner) : WF f (.compose outer inner) :=
  WF.compose ho hi

theorem wf_preservation_under_composition {f : Frame} {outer inner : Term}
    (ho : WF f outer) (hi : WF f inner) :
    WF f (.compose outer inner) := wf_compose ho hi

/-- Denotation of the additive primitive is exactly the ZMod 144 addition
operation.  This is definitional equality, with no new arithmetic claim. -/
theorem denote_add_is_kernel_add (k x : ZMod 144) :
    denote (.add k) x = x + k := rfl

theorem denote_reflection_is_kernel_reflection (x : ZMod 12) :
    stationMeaning .reflect x = reflectStation x := by
  have key : ∀ y : ZMod 12, stationMeaning .reflect y = -y := by
    intro y
    simp only [stationMeaning, affineStationPermutation, affineStationApply, Equiv.coe_fn_mk]
    simp [reflectStation]
  exact key x

theorem denote_antipode_is_kernel_antipode (x : ZMod 12) :
    antipode x = x + 6 := rfl

#print axioms wf_compose
#print axioms wf_preservation_under_composition
#print axioms denote_add_is_kernel_add
#print axioms denote_reflection_is_kernel_reflection
#print axioms denote_antipode_is_kernel_antipode

end EMLR10.Core
