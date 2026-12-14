import IndependentDuodenary.GeometricAdmission

open IndependentDuodenary IndependentDuodenary.RJMJ01
open IndependentDuodenary.RJMJ01.GeometricAdmission

#check compileFrame_decompileFrame
#check decompileFrame_compileFrame
#check station_three_point_reconstruction
#check affine_three_points_separate
#check oriented_frame_card
#check mask_card
#check closed_mask_set_card
#check maskAct_antipodal
#check maskAct_set
#check decodeKeyMask_encodeKeyMask
#check encodeKeyMask_decodeKeyMask
#check coupled_mask_state_card
#check represented_key_card
#check admission_sound
#check admission_complete
#check reject_invalid
#check reject_unauthorized
#check decideAdmission_correct
#check frame_transport_equivariance
#check coupled_intersection_transport
#check keyMask_accumulate_transport

example : (compileFrame ⟨7, true, false⟩).2 = 7 := rfl
example : ((compileFrame ⟨7, true, false⟩).1 : ZMod 12) = 5 := by decide
example : ((compileFrame ⟨7, false, true⟩).1 : ZMod 12) = 7 := by decide
example : ((compileFrame ⟨7, false, false⟩).1 : ZMod 12) = 11 := by decide

example : ¬ Admitted (fun (_ _ : Unit) => True) (fun _ _ => False) () () := by
  exact reject_unauthorized (by simp)
example : ¬ Admitted (fun (_ _ : Unit) => False) (fun _ _ => True) () () := by
  exact reject_invalid (by simp)

#print axioms compileFrame_decompileFrame
#print axioms decompileFrame_compileFrame
#print axioms station_three_point_reconstruction
#print axioms oriented_frame_card
#print axioms mask_card
#print axioms closed_mask_set_card
#print axioms maskAct_set
#print axioms decodeKeyMask_encodeKeyMask
#print axioms encodeKeyMask_decodeKeyMask
#print axioms coupled_mask_state_card
#print axioms represented_key_card
#print axioms admission_sound
#print axioms decideAdmission_correct
#print axioms frame_transport_equivariance
#print axioms coupled_intersection_transport
#print axioms keyMask_accumulate_transport
