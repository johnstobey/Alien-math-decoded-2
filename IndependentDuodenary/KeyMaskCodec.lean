/-
RJM–J01 §IX: closed antipodal masks, affine action on masks, the exact
49,152-state KeyMaskCodec, transition transport, and Clearing–Alignment
intersection equivariance.

Core Lean 4 only. No Mathlib import.
Namespace: IndependentDuodenary.RJMJ01.
-/
import IndependentDuodenary.OrientedFrame

namespace IndependentDuodenary.RJMJ01

/-! ### Six-bit antipodally closed masks (§IX) -/

/-- Six independent membership bits for the antipodal pairs {i, i+6}, i = 0..5. -/
structure Bits6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq

/-- Bit i of a six-bit mask (indices ≥ 6 are never used by `expand`). -/
def Bits6.bitAt (u : Bits6) (i : Nat) : Bool :=
  match i with
  | 0 => u.b0
  | 1 => u.b1
  | 2 => u.b2
  | 3 => u.b3
  | 4 => u.b4
  | _ => u.b5

/-- Expand six bits to the characteristic function of an antipodally closed subset of K. -/
def expand (u : Bits6) : K → Bool := fun k => u.bitAt (k.val % 6)

/-- Antipodal closure: k ∈ C ⇔ k+6 ∈ C. -/
def IsClosed (C : K → Bool) : Prop := ∀ k : K, C (k + 6) = C k

/-- Read the six pair-representatives 0..5 of a closed set. -/
def restrict (C : K → Bool) : Bits6 := ⟨C 0, C 1, C 2, C 3, C 4, C 5⟩

theorem expand_isClosed (u : Bits6) : IsClosed (expand u) := by
  intro k
  have h : ∀ x : K, (x + 6 : K).val % 6 = x.val % 6 := by decide
  unfold expand
  rw [h k]

theorem restrict_expand (u : Bits6) : restrict (expand u) = u := by
  cases u
  rfl

theorem expand_restrict (C : K → Bool) (hC : IsClosed C) : expand (restrict C) = C := by
  funext k
  have key : ∀ j : Nat, (hj : j < 6) → (restrict C).bitAt j = C ⟨j, by omega⟩ := by
    intro j hj
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | n + 6, h => exact absurd h (by omega)
  unfold expand
  rw [key (k.val % 6) (Nat.mod_lt _ (by decide))]
  have hk := k.isLt
  by_cases h : k.val < 6
  · congr 1
    apply Fin.ext
    show k.val % 6 = k.val
    exact Nat.mod_eq_of_lt h
  · have hx := hC ⟨k.val % 6, by omega⟩
    have hxk : (⟨k.val % 6, by omega⟩ : K) + 6 = k := by
      apply Fin.ext
      show (k.val % 6 + 6) % 12 = k.val
      omega
    rw [hxk] at hx
    exact hx.symm

/-! ### Affine action on masks (§IX, §IV.3) -/

/-- Pullback along g⁻¹ where g = (a,b), a a unit: g⁻¹ = (a, −ab), since every unit is self-inverse. -/
def pullback (a b : K) (C : K → Bool) : K → Bool :=
  fun j => C (affApply a (0 - a * b) j)

theorem inverse_left : ∀ a b k : K, isUnit a = true →
    affApply a (0 - a * b) (affApply a b k) = k := by
  decide

theorem antipode_affine : ∀ a c k : K, isUnit a = true →
    affApply a c (k + 6) = affApply a c k + 6 := by
  decide

theorem pullback_isClosed (a b : K) (C : K → Bool) (ha : isUnit a = true)
    (hC : IsClosed C) : IsClosed (pullback a b C) := by
  intro k
  unfold pullback
  rw [antipode_affine a (0 - a * b) k ha]
  exact hC _

/-- Image of a closed mask under the affine map g = (a,b). -/
def maskAct (a b : K) (u : Bits6) : Bits6 := restrict (pullback a b (expand u))

theorem expand_maskAct (a b : K) (u : Bits6) (ha : isUnit a = true) :
    expand (maskAct a b u) = pullback a b (expand u) :=
  expand_restrict _ (pullback_isClosed a b _ ha (expand_isClosed u))

/-- Pointwise bit-level meet (Clearing intersection of two masks). -/
def meet (u v : Bits6) : Bits6 :=
  ⟨u.b0 && v.b0, u.b1 && v.b1, u.b2 && v.b2, u.b3 && v.b3, u.b4 && v.b4, u.b5 && v.b5⟩

theorem bitAt_meet (u v : Bits6) (j : Nat) :
    (meet u v).bitAt j = (u.bitAt j && v.bitAt j) := by
  cases u
  cases v
  rcases j with _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem expand_meet (u v : Bits6) :
    expand (meet u v) = fun k => expand u k && expand v k := by
  funext k
  unfold expand
  exact bitAt_meet u v _

theorem expand_injective (u v : Bits6) (h : expand u = expand v) : u = v := by
  calc u = restrict (expand u) := (restrict_expand u).symm
    _ = restrict (expand v) := by rw [h]
    _ = v := restrict_expand v

/-- Mask equivariance: the affine action commutes with intersection (§IX.1, `maskAct_meet`). -/
theorem maskAct_meet (a b : K) (u v : Bits6) (ha : isUnit a = true) :
    maskAct a b (meet u v) = meet (maskAct a b u) (maskAct a b v) := by
  apply expand_injective
  rw [expand_maskAct a b _ ha, expand_meet, expand_meet]
  rw [expand_maskAct a b u ha, expand_maskAct a b v ha]
  rfl

/-! ### Six-bit ↔ Fin 64 (cardinality 64) -/

/-- Pack six bits into a natural number < 64. -/
def toNat (u : Bits6) : Nat :=
  (if u.b0 then 1 else 0) + 2 * (if u.b1 then 1 else 0)
    + 4 * (if u.b2 then 1 else 0) + 8 * (if u.b3 then 1 else 0)
    + 16 * (if u.b4 then 1 else 0) + 32 * (if u.b5 then 1 else 0)

/-- Unpack a natural number < 64 into six bits. -/
def ofNat (n : Nat) : Bits6 :=
  ⟨n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1,
    (n / 8) % 2 == 1, (n / 16) % 2 == 1, (n / 32) % 2 == 1⟩

/-- Split all six Bool fields into concrete cases. -/
theorem bits6_cases (u : Bits6) (P : Bits6 → Prop)
    (h : ∀ a b c d e f : Bool, P ⟨a, b, c, d, e, f⟩) : P u := by
  rcases u with ⟨a, b, c, d, e, f⟩
  exact h a b c d e f

theorem toNat_lt (u : Bits6) : toNat u < 64 := by
  refine bits6_cases u (fun u => toNat u < 64) ?_
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem ofNat_toNat (u : Bits6) : ofNat (toNat u) = u := by
  refine bits6_cases u (fun u => ofNat (toNat u) = u) ?_
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem toNat_ofNat : ∀ n : Fin 64, toNat (ofNat n.val) = n.val := by
  decide

/-- The 64 six-bit masks are in bijection with Fin 64. -/
def maskEquivBits : RJMEquiv Bits6 (Fin 64) where
  toFun u := ⟨toNat u, toNat_lt u⟩
  invFun n := ofNat n.val
  left_inv := ofNat_toNat
  right_inv := fun n => Fin.ext (toNat_ofNat n)

/-- The six-bit carrier is the literal set of antipodally closed subsets (§IX). -/
def closedMaskSetEquiv : RJMEquiv Bits6 {C : K → Bool // IsClosed C} where
  toFun u := ⟨expand u, expand_isClosed u⟩
  invFun C := restrict C.1
  left_inv := restrict_expand
  right_inv := fun C => Subtype.ext (expand_restrict C.1 C.2)

/-! ### Kernel of the action and its 12 induced permutations (§VI.3) -/

/-- The induced permutation of the 64 closed masks, as a table. -/
def maskTable (a b : K) : List Nat :=
  (List.range 64).map (fun n => toNat (maskAct a b (ofNat n)))

/-- The action is trivial exactly on the four-element kernel {(1,0),(1,6),(7,0),(7,6)}. -/
theorem maskAct_kernel : ∀ a b : K, isUnit a = true →
    (maskTable a b = List.range 64 ↔
      ((a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 6) ∨ (a = 7 ∧ b = 0) ∨ (a = 7 ∧ b = 6))) := by
  decide

/-- The 48 affine maps induce exactly twelve distinct permutations of the closed masks. -/
theorem maskAct_image_count :
    ((unitAffs.map (fun p => maskTable p.1 p.2)).eraseDups).length = 12 := by
  decide

/-! ### Station, codec, and carrier -/

/-- Carrier S = K × M × M: station, Clearing–Alignment history AW, history FE. -/
abbrev StationKey := K × Bits6 × Bits6

/-- Coded carrier Q = Fin 3 × F₂² × F₂^12 (modality, two intercept bits, twelve complement bits). -/
abbrev Coded := Fin 3 × Bool × Bool × Bits6 × Bits6

/-- Intercept value e = b₀ + 2·b₁ (domain 0..3). -/
def eOf (b0 b1 : Bool) : Nat := (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0)

/-- Station reconstruction k = 9e + 4m (mod 12). -/
def kOf (m : Nat) (b0 b1 : Bool) : Nat := (9 * eOf b0 b1 + 4 * m) % 12

theorem eOf_lt : ∀ b0 b1 : Bool, eOf b0 b1 < 4 := by decide

theorem eOf_bits : ∀ b0 b1 : Bool,
    (eOf b0 b1 % 2 == 1) = b0 ∧ (eOf b0 b1 / 2 == 1) = b1 := by
  decide

theorem kOf_crt : ∀ m : Fin 3, ∀ b0 b1 : Bool,
    kOf m.val b0 b1 % 3 = m.val ∧ kOf m.val b0 b1 % 4 = eOf b0 b1 := by
  decide

theorem crt_station : ∀ x : K, kOf (x.val % 3) (x.val % 4 % 2 == 1) (x.val % 4 / 2 == 1)
    = x.val := by
  decide

/-- encodeKeyMask(k, C_AW, C_FE) = (m, (b₀,b₁), σ) with m = k mod 3, e = k mod 4. -/
def encodeKeyMask (s : StationKey) : Coded :=
  (⟨s.1.val % 3, Nat.mod_lt _ (by decide)⟩,
    (s.1.val % 4) % 2 == 1, (s.1.val % 4) / 2 == 1, s.2.1, s.2.2)

/-- decodeKeyMask: the inverse, reconstructing k = 9e + 4m (mod 12). -/
def decodeKeyMask : Coded → StationKey
  | (m, b0, b1, aw, fe) =>
    (⟨kOf m.val b0 b1, Nat.mod_lt _ (by decide)⟩, aw, fe)

theorem decode_encode (s : StationKey) : decodeKeyMask (encodeKeyMask s) = s := by
  obtain ⟨k, aw, fe⟩ := s
  have hc := crt_station k
  simp only [decodeKeyMask, encodeKeyMask]
  congr 1
  exact Fin.ext hc

theorem encode_decode (q : Coded) : encodeKeyMask (decodeKeyMask q) = q := by
  obtain ⟨m, b0, b1, aw, fe⟩ := q
  have hm := (kOf_crt m b0 b1).1
  have he := (kOf_crt m b0 b1).2
  have hb := eOf_bits b0 b1
  simp only [decodeKeyMask, encodeKeyMask]
  have hmod : (⟨kOf m.val b0 b1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = m :=
    Fin.ext hm
  rw [hmod]
  rw [he, hb.1, hb.2]

/-- The exact inverse KeyMaskCodec: S ≃ Q (49,152 states on both sides). -/
def keyMaskCodec : RJMEquiv StationKey Coded where
  toFun := encodeKeyMask
  invFun := decodeKeyMask
  left_inv := decode_encode
  right_inv := encode_decode

/-- Cardinality arithmetic: |S| = 12·64·64 = 49,152 and |Q| = 3·2·2·64·64 = 49,152. -/
theorem carrier_cardinality : 12 * 64 * 64 = 49152 ∧ 3 * 2 * 2 * 64 * 64 = 49152 := by
  decide

/-! ### Transition transport (§IX.3) -/

/-- Transported operation T̂ = encodeKeyMask ∘ T ∘ decodeKeyMask. -/
def transportKeyMask (T : StationKey → StationKey) (q : Coded) : Coded :=
  encodeKeyMask (T (decodeKeyMask q))

/-- Commuting diagram, direction 1: T̂ ∘ Encode = Encode ∘ T. -/
theorem transport_encode (T : StationKey → StationKey) (s : StationKey) :
    transportKeyMask T (encodeKeyMask s) = encodeKeyMask (T s) := by
  unfold transportKeyMask
  rw [decode_encode]

/-- Commuting diagram, direction 2: Decode ∘ T̂ = T ∘ Decode. -/
theorem decode_transport (T : StationKey → StationKey) (q : Coded) :
    decodeKeyMask (transportKeyMask T q) = T (decodeKeyMask q) := by
  unfold transportKeyMask
  rw [decode_encode]

/-! ### Clearing–Alignment accumulation and frame-transport equivariance (§IX.1) -/

/-- Accumulate a closed input constraint π into both histories; the station is retained. -/
def accumulate (π : Bits6) (s : StationKey) : StationKey :=
  (s.1, meet s.2.1 π, meet s.2.2 π)

/-- Effective mask: the intersection of the two histories. -/
def effectiveMask (s : StationKey) : Bits6 := meet s.2.1 s.2.2

/-- Affine action on a whole state: station forward, both histories by image. -/
def actStation (a b : K) (s : StationKey) : StationKey :=
  (affApply a b s.1, maskAct a b s.2.1, maskAct a b s.2.2)

/-- Frame transport commutes with accumulation (`frameTransport_accumulate`, `frame_transport_equivariance`). -/
theorem frame_transport_equivariance (a b : K) (π : Bits6) (s : StationKey)
    (ha : isUnit a = true) :
    actStation a b (accumulate π s) = accumulate (maskAct a b π) (actStation a b s) := by
  obtain ⟨k, aw, fe⟩ := s
  simp only [actStation, accumulate, maskAct_meet a b _ _ ha]

/-- Coupled intersection transport: g[S'] = g[C_AW] ∩ g[C_FE] (`coupled_intersection_transport`). -/
theorem coupled_intersection_transport (a b : K) (s : StationKey) (ha : isUnit a = true) :
    maskAct a b (effectiveMask s) = effectiveMask (actStation a b s) := by
  obtain ⟨k, aw, fe⟩ := s
  simp only [effectiveMask, actStation]
  exact maskAct_meet a b aw fe ha

end IndependentDuodenary.RJMJ01
