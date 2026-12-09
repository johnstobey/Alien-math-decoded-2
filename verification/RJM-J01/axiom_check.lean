import IndependentDuodenary.GeometricAdmission
import IndependentDuodenary.KeyMaskCodec
import IndependentDuodenary.OrientedFrame
open IndependentDuodenary.RJMJ01

#eval (maskTable 1 0) == List.range 64
#eval (maskTable 7 6) == List.range 64
#eval (maskTable 5 0) == List.range 64
#eval ((unitAffs.map (fun p => maskTable p.1 p.2)).eraseDups).length
#print axioms unit_sign_reconstruction
#print axioms decompile_compile
#print axioms compile_decompile
#print axioms decompile_unit
#print axioms oriented_frame_card
#print axioms triangle_vertices_correct
#print axioms square_vertices_correct
#print axioms station_three_point_reconstruction
#print axioms affine_three_points_separate
#print axioms expand_isClosed
#print axioms restrict_expand
#print axioms expand_restrict
#print axioms inverse_left
#print axioms antipode_affine
#print axioms pullback_isClosed
#print axioms expand_maskAct
#print axioms bitAt_meet
#print axioms expand_meet
#print axioms expand_injective
#print axioms maskAct_meet
#print axioms bits6_cases
#print axioms toNat_lt
#print axioms ofNat_toNat
#print axioms toNat_ofNat
#print axioms maskAct_kernel
#print axioms maskAct_image_count
#print axioms eOf_lt
#print axioms eOf_bits
#print axioms kOf_crt
#print axioms crt_station
#print axioms decode_encode
#print axioms encode_decode
#print axioms carrier_cardinality
#print axioms transport_encode
#print axioms decode_transport
#print axioms frame_transport_equivariance
#print axioms coupled_intersection_transport
#print axioms admission_sound
#print axioms admission_complete
#print axioms admitted_iff
#print axioms reject_invalid
#print axioms reject_unauthorized
#print axioms execute_rejected
#print axioms execute_admitted
#print axioms admission_transport
