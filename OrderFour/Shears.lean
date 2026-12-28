import OrderFour.Character

/- Section 2. The unnormalised Gram identities are preserved by arbitrary
unit phases depending only on the two low bits. Work directly with the
cyclic character, so no choice of dual CRT units is needed. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour
open Finset
variable {N k : ℕ} [NeZero N]
variable {A B : Finset (ZMod N)}

theorem half_phase (eq : N=4*k) (x : ZMod N) :
    ZMod.stdAddChar ((2*k) • x) = (-1 : ℂ)^x.val := by
  have z : ZMod.stdAddChar (1 : ZMod N) = Pure.root N := by
    simpa [Pure.root] using ZMod.stdAddChar_coe (N:=N) (1:ℤ)
  have pp := (Pure.primitive (NeZero.pos N)).pow (a:=2*k) (b:=2) (NeZero.pos N)
      (by rw [eq];ring)
  have e : ZMod.stdAddChar ((2*k) • (1 : ZMod N)) = -1 := by
    rw [AddChar.map_nsmul_eq_pow,z,pp.eq_neg_one_of_two_right]
  rw [← e,← AddChar.map_nsmul_eq_pow]
  congr 1
  rw [smul_comm,nsmul_one,ZMod.natCast_zmod_val]

theorem odd_zero (eq : N=4*k) {d : ZMod N} (z : mask B d = 0) :
    ∑ y ∈ B, ZMod.stdAddChar (y*d) * (-1:ℂ)^(y*d).val = 0 := by
  have hc : Nat.Coprime (1+2*k) N := by
    have f : Nat.Coprime (1+2*k) (2*k) :=
      Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
    have v : Nat.Coprime (1+2*k) 2 := Nat.Coprime.of_dvd_right (Nat.dvd_mul_right 2 k) f
    rw [show N = 2*(2*k) by rw [eq];ring]
    exact v.mul_right f
  have hz := unit_invariance z _ hc
  refine Eq.trans (sum_congr rfl fun y _ => ?_) hz
  rw [← half_phase eq,← AddChar.map_add_eq_mul,add_smul,one_smul,mul_add,
    nsmul_eq_mul,nsmul_eq_mul,mul_left_comm y]

def lowBit (x : ZMod N) := x.val % 2

theorem low_map (eq : N=4*k) (x : ZMod N) :
    (x.val : ZMod 2) = ZMod.castHom (show 2 ∣ N by rw [eq];omega) (ZMod 2) x := by
  rw [← map_natCast (ZMod.castHom (show 2 ∣ N by rw [eq];omega) (ZMod 2)) x.val,
    ZMod.natCast_zmod_val]

theorem low_sub (eq : N=4*k) {x z : ZMod N} (ne : lowBit x ≠ lowBit z) :
    lowBit (x-z) = 1 := by
  have n : ((x-z).val:ZMod 2) ≠ 0 := by
    rw [low_map eq,map_sub,← low_map eq,← low_map eq,sub_ne_zero]
    exact fun h => ne ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  rw [Ne, ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero] at n
  unfold lowBit
  omega

omit [NeZero N] in
theorem low_mul (eq : N=4*k) (x z : ZMod N) :
    lowBit (x*z) = (lowBit x * lowBit z)%2 := by
  unfold lowBit
  rw [ZMod.val_mul,Nat.mod_mod_of_dvd _ (show 2 ∣ N by rw [eq];omega),
    ← Nat.mul_mod]

theorem separate (eq : N = 4*k) {x z : ZMod N} (ne : lowBit x ≠ lowBit z)
    (hz : mask B (x-z) = 0) (b : ℕ) :
    ∑ y ∈ B with lowBit y = b, ZMod.stdAddChar (y*(x-z)) = 0 := by
  let f (y : ZMod N) := ZMod.stdAddChar (y*(x-z))
  let pos := B.filter fun y => lowBit y = 0
  let neg := B.filter fun y => ¬lowBit y = 0
  have h1 : (∑ y ∈ pos, f y) + ∑ y ∈ neg, f y = 0 :=
    (sum_filter_add_sum_filter_not B _ f).trans hz
  let g (y : ZMod N) := f y * (-1:ℂ)^(y*(x-z)).val
  have h2 : (∑ y ∈ pos, g y) + ∑ y ∈ neg, g y = 0 :=
    (sum_filter_add_sum_filter_not B _ g).trans (odd_zero eq hz)
  have em (y : ZMod N) : (y*(x-z)).val % 2 = lowBit y := by
    change lowBit _ = _
    rw [low_mul eq,low_sub eq ne,mul_one]
    exact Nat.mod_mod _ _
  have t : (∑ y ∈ pos, g y) = ∑ y ∈ pos, f y := by
    refine sum_congr rfl fun y hy => ?_
    have even := Nat.even_iff.mpr ((em y).trans (mem_filter.mp hy).2)
    simp [g,even.neg_one_pow]
  have u : (∑ y ∈ neg, g y) = -∑ y ∈ neg, f y := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun y hy => ?_
    have odd : Odd (y*(x-z)).val := by
      rw [Nat.odd_iff,em]
      have h := (mem_filter.mp hy).2
      unfold lowBit at h ⊢
      omega
    simp [g,odd.neg_pow]
  rw [t,u,← sub_eq_add_neg] at h2
  have same := sub_eq_zero.mp h2
  rw [← same,← two_mul] at h1
  have zp := (mul_eq_zero.mp h1).resolve_left (by norm_num : (2:ℂ) ≠ 0)
  by_cases hb : b=0
  · subst b; exact zp
  by_cases h : b=1
  · have e : (B.filter fun y => lowBit y = b) = neg := by
      apply Finset.filter_congr
      intro y _
      unfold lowBit
      omega
    rw [e]
    exact same.symm.trans zp
  · apply sum_eq_zero
    intro y hy
    have e := (mem_filter.mp hy).2
    unfold lowBit at e
    omega

end OrderFour
