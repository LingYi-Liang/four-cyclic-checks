import OrderFour.Switch
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool}

def ByLow (D : Finset (ZMod N)) (r : ZMod N → Bool) :=
  ∀ x ∈ D, ∀ z ∈ D, r x ≠ r z → bit x ≠ bit z

omit [NeZero N] in
theorem halves_union {i j : Bool} (ne : i≠j) : W = half W t i ∪ half W t j := by
  ext w
  simp only [half,mem_union,mem_filter]
  have both : t w=i ∨ t w=j := by
    have aux : ∀ a b c : Bool, b≠c → a=b ∨ a=c := by decide
    exact aux _ _ _ ne
  tauto

omit [NeZero N] in
theorem halves_disjoint {i j : Bool} (ne : i≠j) :
    Disjoint (half W t i) (half W t j) := by
  apply disjoint_left.mpr
  exact fun _ hi hj => ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem Switch.distinct (gate : Switch M A B e D W r t)
    (sp : Spectral A B) (eq : N=4*M)
    {x z y w} (hx : x ∈ D) (hz : z ∈ D) (hy : y ∈ W) (hw : w ∈ W)
    (ne : r x ≠ r z) (diff : t y ≠ t w) :
    let V := twisted (shearPhase e)
    V x y * V z w ≠ V x w * V z y := by
  have f := Pairing.signed sp eq e
  have hr := gate.rows (r x)
  have opposite := half_opposite f hr (filter_subset _ _) (halves_union diff)
    (halves_disjoint diff) (gate.cols _) (gate.cols _)
    (mem_filter.mpr ⟨hx,rfl⟩) (mem_sdiff.mpr ⟨hz,fun h => ne (mem_filter.mp h).2.symm⟩)
    (mem_filter.mpr ⟨hy,rfl⟩) (mem_filter.mpr ⟨hw,rfl⟩)
  let V := twisted (N:=N) (shearPhase e)
  have same : V x y * V z w = -(V x w * V z y) :=
    Bridge.crossOfOrthogonal _ _ _ _ _ _ 1 one_ne_zero (eq_neg_iff_add_eq_zero.mp opposite)
      ((mul_comm _ _).trans (f.row.unit z y)) ((mul_comm _ _).trans (f.row.unit z w))
  change V x y * V z w ≠ V x w * V z y
  intro bad
  have h : (2:ℂ) * (V x w * V z y) = 0 := by
    rw [two_mul];exact eq_neg_iff_add_eq_zero.mp (bad.symm.trans same)
  exact (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
    (mul_ne_zero (f.row.ne x w) (f.row.ne z y))) h

omit [NeZero N] in
theorem bits_equal {x y : ZMod N} (h : bit x=bit y) : lowBit x=lowBit y := by
  unfold bit at h
  rw [decide_eq_decide] at h
  unfold lowBit at *
  omega

theorem Switch.directions (gate : Switch M A B e D W r t)
    (sp : Spectral A B) (eq : N=4*M) (odd : Odd M) : ByLow D r ∨ ByLow W t := by
  by_contra! bad
  obtain ⟨nr,nt⟩ := bad
  unfold ByLow at nr nt
  push Not at nr nt
  obtain ⟨x,hx,z,hz,rz,bx⟩ := nr
  obtain ⟨y,hy,w,hw,tw,by'⟩ := nt
  apply gate.distinct sp eq hx hz hy hw rz tw
  apply (cross_eq e (Or.inl (bits_equal bx))).mpr
  have he : (colour eq x-colour eq z)*(colour eq y-colour eq w)=0 := by
    have small : ∀ i j k l : ZMod 4, i.val%2=j.val%2 → k.val%2=l.val%2 →
        (i-j)*(k-l)=0 := by decide
    exact small _ _ _ _ (by rw [colour_low eq,colour_low eq];exact bits_equal bx)
      (by rw [colour_low eq,colour_low eq];exact bits_equal by')
  rw [← map_sub,← map_sub,← map_mul] at he
  have kill := (cofactor_kernel eq (colour eq) _).mpr he
  obtain ⟨s,hs⟩ := gate.sub x hx z hz y hy w hw
  have div : 4 • ((x-z)*(y-w))=0 := by
    have zero : (4:ZMod N)*M=0 := by
      rw [← Nat.cast_ofNat (R:=ZMod N) (n:=4),← Nat.cast_mul,← eq,ZMod.natCast_self]
    rw [hs,nsmul_eq_mul,Nat.cast_ofNat,← mul_assoc,zero,zero_mul]
  have d := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr div)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)
  have cp : Nat.Coprime 4 M := (Nat.coprime_two_left.mpr odd).pow_left 2
  rw [cp.gcd_eq_one,addOrderOf_dvd_iff_nsmul_eq_zero,one_smul] at d
  exact d

end OrderFour.Changes
