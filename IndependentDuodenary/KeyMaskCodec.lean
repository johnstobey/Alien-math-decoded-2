import IndependentDuodenary.OrientedFrame
import IndependentDuodenary.SourceKeyRepresentation

/-! Exact codec between the station and two closed masks and the existing
RepresentedKey carrier. This does not identify legacy register dynamics. -/
namespace IndependentDuodenary
namespace RJMJ01

def Mask := { c : ZMod 12 → ZMod 2 // ∀ k, c k = c (k + 6) }

def maskSet (c : Mask) : Set (ZMod 12) := {k | c.val k = 1}

theorem maskSet_antipodal (c : Mask) (k : ZMod 12) :
    k ∈ maskSet c ↔ k + 6 ∈ maskSet c := by
  change c.val k = 1 ↔ c.val (k + 6) = 1
  rw [← c.property k]

theorem binary_membership_iff_eq : ∀ x y : ZMod 2,
    ((x = 1 ↔ y = 1) ↔ x = y) := by decide

theorem antipodal_mask_characterization (c : ZMod 12 → ZMod 2) :
    (∀ k, c k = 1 ↔ c (k + 6) = 1) ↔ (∀ k, c k = c (k + 6)) := by
  constructor
  · intro h k
    exact (binary_membership_iff_eq _ _).mp (h k)
  · intro h k
    exact (binary_membership_iff_eq _ _).mpr (h k)

def pairIndex (k : ZMod 12) : Fin 6 :=
  ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩

def pairLow (i : Fin 6) : ZMod 12 := (i.val : ZMod 12)
def pairHigh (i : Fin 6) : ZMod 12 := pairLow i + 6

theorem pairIndex_add_six : ∀ k : ZMod 12,
    pairIndex (k + 6) = pairIndex k := by decide

theorem pairIndex_low : ∀ i : Fin 6, pairIndex (pairLow i) = i := by decide

theorem pairIndex_high : ∀ i : Fin 6, pairIndex (pairHigh i) = i := by decide

theorem pair_representative : ∀ k : ZMod 12,
    k = pairLow (pairIndex k) ∨ k = pairHigh (pairIndex k) := by decide

theorem pairLow_lt : ∀ i : Fin 6, (pairLow i).val < 6 := by decide

theorem pairHigh_not_lt : ∀ i : Fin 6, ¬ (pairHigh i).val < 6 := by decide

theorem low_reconstruct : ∀ k : ZMod 12,
    k.val < 6 → pairLow (pairIndex k) = k := by decide

theorem high_reconstruct : ∀ k : ZMod 12,
    ¬ k.val < 6 → pairHigh (pairIndex k) = k := by decide

def ClosedMaskSet := { C : Set (ZMod 12) // ∀ k, k ∈ C ↔ k + 6 ∈ C }

noncomputable def fromClosedMaskSet (C : ClosedMaskSet) : Mask := by
  classical
  refine ⟨fun k => if k ∈ C.val then 1 else 0, ?_⟩
  intro k
  by_cases h : k ∈ C.val
  · have h' := (C.property k).mp h
    simp [h, h']
  · have h' : k + 6 ∉ C.val := fun hk => h ((C.property k).mpr hk)
    simp [h, h']

theorem binary_not_one_zero : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide

noncomputable def closedMaskSetEquiv : Mask ≃ ClosedMaskSet where
  toFun c := ⟨maskSet c, maskSet_antipodal c⟩
  invFun := fromClosedMaskSet
  left_inv c := by
    classical
    apply Subtype.ext
    funext k
    by_cases h : c.val k = 1
    · simp [fromClosedMaskSet, maskSet, h]
    · have hz := binary_not_one_zero _ h
      simp [fromClosedMaskSet, maskSet, hz]
  right_inv C := by
    classical
    apply Subtype.ext
    ext k
    by_cases h : k ∈ C.val <;> simp [fromClosedMaskSet, maskSet, h]

abbrev PairBits := Fin 6 → ZMod 2

def compressMask (c : Mask) : PairBits := fun i => c.val (pairLow i)

def expandMask (v : PairBits) : Mask :=
  ⟨fun k => v (pairIndex k), fun k => by dsimp only; rw [pairIndex_add_six]⟩

@[simp] theorem compress_expand (v : PairBits) : compressMask (expandMask v) = v := by
  funext i
  change v (pairIndex (pairLow i)) = v i
  rw [pairIndex_low]

@[simp] theorem expand_compress (c : Mask) : expandMask (compressMask c) = c := by
  apply Subtype.ext
  funext k
  change c.val (pairLow (pairIndex k)) = c.val k
  rcases pair_representative k with h | h
  · exact congrArg c.val h.symm
  · calc
      c.val (pairLow (pairIndex k)) = c.val (pairHigh (pairIndex k)) :=
        c.property (pairLow (pairIndex k))
      _ = c.val k := congrArg c.val h.symm

def maskEquivBits : Mask ≃ PairBits where
  toFun := compressMask
  invFun := expandMask
  left_inv := expand_compress
  right_inv := compress_expand

theorem mask_card : Nat.card Mask = 64 := by
  rw [Nat.card_congr maskEquivBits, Nat.card_eq_fintype_card]
  simp [PairBits, Fintype.card_fun, ZMod.card]

theorem closed_mask_set_card : Nat.card ClosedMaskSet = 64 := by
  rw [← Nat.card_congr closedMaskSetEquiv, mask_card]

theorem affine_antipode_commute : ∀ (p : AffineStationParameter) (k : ZMod 12),
    affineStationApply p (k + 6) = affineStationApply p k + 6 := by decide

def maskAct (p : AffineStationParameter) (c : Mask) : Mask :=
  ⟨fun k => c.val (affineStationApply (affineStationInverse p) k),
    fun k => by
      dsimp only
      rw [affine_antipode_commute (affineStationInverse p) k]
      exact c.property _⟩

theorem maskAct_antipodal (p : AffineStationParameter) (c : Mask) (k : ZMod 12) :
    k ∈ maskSet (maskAct p c) ↔ k + 6 ∈ maskSet (maskAct p c) :=
  maskSet_antipodal (maskAct p c) k

theorem maskAct_set (p : AffineStationParameter) (c : Mask) :
    maskSet (maskAct p c) = (affineStationPermutation p) '' maskSet c := by
  ext k
  change c.val (affineStationApply (affineStationInverse p) k) = 1 ↔
    ∃ x, c.val x = 1 ∧ affineStationPermutation p x = k
  have hi : affineStationApply (affineStationInverse p) k =
      (affineStationPermutation p).symm k := by
    change affineStationPermutation (affineStationInverse p) k =
      (affineStationPermutation p).symm k
    exact congrArg (fun f : Equiv.Perm (ZMod 12) => f k) (affine_permutation_inverse p)
  rw [hi]
  constructor
  · intro h
    exact ⟨(affineStationPermutation p).symm k, h,
      (affineStationPermutation p).apply_symm_apply k⟩
  · rintro ⟨x, hx, h⟩
    rw [← h, (affineStationPermutation p).symm_apply_apply x]
    exact hx

def maskMeet (c d : Mask) : Mask :=
  ⟨fun k => c.val k * d.val k, fun k => by dsimp only; rw [← c.property k, ← d.property k]⟩

theorem binary_meet_membership : ∀ x y : ZMod 2,
    (x * y = 1 ↔ x = 1 ∧ y = 1) := by decide

theorem maskMeet_set (c d : Mask) : maskSet (maskMeet c d) = maskSet c ∩ maskSet d := by
  ext k
  change c.val k * d.val k = 1 ↔ c.val k = 1 ∧ d.val k = 1
  exact binary_meet_membership _ _

theorem maskAct_meet (p : AffineStationParameter) (c d : Mask) :
    maskAct p (maskMeet c d) = maskMeet (maskAct p c) (maskAct p d) := by
  apply Subtype.ext
  rfl

def packMaskBits (aw fe : PairBits) : KeyComplement :=
  fun k => if k.val < 6 then aw (pairIndex k) else fe (pairIndex k)

def unpackAW (v : KeyComplement) : PairBits := fun i => v (pairLow i)
def unpackFE (v : KeyComplement) : PairBits := fun i => v (pairHigh i)

@[simp] theorem unpackAW_pack (aw fe : PairBits) : unpackAW (packMaskBits aw fe) = aw := by
  funext i
  simp [unpackAW, packMaskBits, pairLow_lt, pairIndex_low]

@[simp] theorem unpackFE_pack (aw fe : PairBits) : unpackFE (packMaskBits aw fe) = fe := by
  funext i
  simp [unpackFE, packMaskBits, pairHigh_not_lt, pairIndex_high]

@[simp] theorem pack_unpack (v : KeyComplement) : packMaskBits (unpackAW v) (unpackFE v) = v := by
  funext k
  by_cases h : k.val < 6
  · simp [packMaskBits, unpackAW, h, low_reconstruct k h]
  · simp [packMaskBits, unpackFE, h, high_reconstruct k h]

def stationParts (k : ZMod 12) : KeyMetadata × KeyBinary :=
  (⟨k.val % 3, Nat.mod_lt _ (by decide)⟩,
    fun i => if i.val = 0 then ((k.val % 2 : ℕ) : ZMod 2)
      else (((k.val / 2) % 2 : ℕ) : ZMod 2))

def stationFromParts (p : KeyMetadata × KeyBinary) : ZMod 12 :=
  ((9 * ((p.2 0).val + 2 * (p.2 1).val) + 4 * p.1.val : ℕ) : ZMod 12)

@[simp] theorem stationFromParts_parts : ∀ k : ZMod 12,
    stationFromParts (stationParts k) = k := by decide

@[simp] theorem stationParts_fromParts : ∀ p : KeyMetadata × KeyBinary,
    stationParts (stationFromParts p) = p := by decide

abbrev CoupledMaskState := ZMod 12 × Mask × Mask

def encodeKeyMask (s : CoupledMaskState) : RepresentedKey :=
  ⟨(stationParts s.1).1, (stationParts s.1).2,
    packMaskBits (compressMask s.2.1) (compressMask s.2.2)⟩

def decodeKeyMask (q : RepresentedKey) : CoupledMaskState :=
  (stationFromParts (q.metadata, q.binaryIntercept),
    expandMask (unpackAW q.complementIntercept),
    expandMask (unpackFE q.complementIntercept))

@[simp] theorem decodeKeyMask_encodeKeyMask (s : CoupledMaskState) :
    decodeKeyMask (encodeKeyMask s) = s := by
  rcases s with ⟨k, aw, fe⟩
  simp [encodeKeyMask, decodeKeyMask]

@[simp] theorem encodeKeyMask_decodeKeyMask (q : RepresentedKey) :
    encodeKeyMask (decodeKeyMask q) = q := by
  rcases q with ⟨m, b, v⟩
  simp [encodeKeyMask, decodeKeyMask]

def keyMaskCodec : CoupledMaskState ≃ RepresentedKey where
  toFun := encodeKeyMask
  invFun := decodeKeyMask
  left_inv := decodeKeyMask_encodeKeyMask
  right_inv := encodeKeyMask_decodeKeyMask

def coupledMaskBitsEquiv : CoupledMaskState ≃ ZMod 12 × PairBits × PairBits where
  toFun s := (s.1, compressMask s.2.1, compressMask s.2.2)
  invFun s := (s.1, expandMask s.2.1, expandMask s.2.2)
  left_inv s := by rcases s with ⟨k, aw, fe⟩; simp
  right_inv s := by rcases s with ⟨k, aw, fe⟩; simp

theorem coupled_mask_state_card : Nat.card CoupledMaskState = 49152 := by
  rw [Nat.card_congr coupledMaskBitsEquiv, Nat.card_eq_fintype_card]
  simp only [PairBits, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  try norm_num

theorem represented_key_card : Nat.card RepresentedKey = 49152 := by
  rw [← Nat.card_congr keyMaskCodec, coupled_mask_state_card]

def transportKeyMask (T : CoupledMaskState → CoupledMaskState) :
    RepresentedKey → RepresentedKey := encodeKeyMask ∘ T ∘ decodeKeyMask

theorem transportKeyMask_encode (T : CoupledMaskState → CoupledMaskState)
    (s : CoupledMaskState) : transportKeyMask T (encodeKeyMask s) = encodeKeyMask (T s) := by
  simp [transportKeyMask, Function.comp_def]

theorem transportKeyMask_decode (T : CoupledMaskState → CoupledMaskState)
    (q : RepresentedKey) : decodeKeyMask (transportKeyMask T q) = T (decodeKeyMask q) := by
  simp [transportKeyMask, Function.comp_def]

end RJMJ01
end IndependentDuodenary
