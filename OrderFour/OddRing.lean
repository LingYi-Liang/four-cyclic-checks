import OrderFour.Quarter
import OrderFour.Physical
import Mathlib.RingTheory.Ideal.Quotient.Operations

/- Algebraic integers with odd rational denominators. The quotient by
two need not be a field. The proof only uses that it is a nonzero
ring and that roots of unity remain units. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Reduction

def coeffs : Subring ℂ where
  carrier := {x | ∃ n : ℕ, Odd n ∧ IsIntegral ℤ ((n:ℂ)*x)}
  one_mem' := ⟨1,odd_one,by simpa using (isIntegral_natCast (R:=ℤ) (B:=ℂ) 1)⟩
  zero_mem' := ⟨1,odd_one,by simpa using (isIntegral_natCast (R:=ℤ) (B:=ℂ) 0)⟩
  neg_mem' := by
    rintro x ⟨n,h,i⟩
    exact ⟨n,h,by rw [mul_neg];exact i.neg⟩
  add_mem' := by
    rintro x y ⟨m,hm,im⟩ ⟨n,hn,inn⟩
    refine ⟨m*n,hm.mul hn,?_⟩
    rw [Nat.cast_mul,mul_add,mul_comm (m:ℂ) n,mul_assoc,
      mul_comm (n:ℂ) m,mul_assoc]
    exact ((isIntegral_natCast n).mul im).add ((isIntegral_natCast m).mul inn)
  mul_mem' := by
    rintro x y ⟨m,hm,im⟩ ⟨n,hn,inn⟩
    refine ⟨m*n,hm.mul hn,?_⟩
    rw [Nat.cast_mul,mul_mul_mul_comm]
    exact im.mul inn

def twoIdeal : Ideal coeffs := Ideal.span {(2:coeffs)}
abbrev Residue := ↥coeffs ⧸ twoIdeal
def reduce : ↥coeffs →+* Residue := Ideal.Quotient.mk twoIdeal

theorem proper : twoIdeal ≠ ⊤ := by
  apply (Ideal.ne_top_iff_one _).mpr
  intro h
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp h
  have e : (1:ℂ) = 2*(z:ℂ) := by
    have h0 := congrArg coeffs.subtype hz
    rw [map_one,map_mul,map_ofNat] at h0
    exact h0
  obtain ⟨n,odd,i⟩ := z.property
  have d := Quarter.integralQuarter (2*n) _ i (by
    push_cast
    calc
      (4:ℂ)*((n:ℂ)*z) = 2*n*(2*(z:ℂ)) := by ring
      _ = _ := by rw [← e,mul_one])
  rw [Nat.odd_iff] at odd
  omega

instance : Nontrivial Residue := Ideal.Quotient.nontrivial_iff.mpr proper

theorem two_zero : (2:Residue)=0 := by
  rw [← map_ofNat reduce 2]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)

theorem char_two (x : Residue) : x+x=0 := by rw [← two_mul,two_zero,zero_mul]

theorem neg (x : Residue) : -x=x := neg_eq_of_add_eq_zero_left (char_two _)

theorem root_mem {n : ℕ} [NeZero n] (x : ZMod n) : ZMod.stdAddChar x ∈ coeffs :=
  ⟨1,odd_one, by rw [Nat.cast_one,one_mul];exact (primitiveChar x).isIntegral (addOrderOf_pos _)⟩

theorem inverse_mem {k : ℕ} (hk : Odd k) : (k:ℂ)⁻¹ ∈ coeffs := by
  have nz : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Nat.odd_iff] at hk;omega)
  exact ⟨k,hk,by rw [mul_inv_cancel₀ nz];simpa using (isIntegral_natCast (R:=ℤ) (B:=ℂ) 1)⟩

theorem phase_mem (e i j) : shearPhase e i j ∈ coeffs := by
  have im : Complex.I ∈ coeffs := by
    refine ⟨1,odd_one,?_⟩
    rw [Nat.cast_one,one_mul]
    exact Complex.isPrimitiveRoot_I.isIntegral (by decide)
  unfold shearPhase
  split
  · split
    · exact im
    · exact coeffs.neg_mem im
  · exact coeffs.one_mem

variable {N : ℕ} [NeZero N]

def entry (e : Bool) (x y : ZMod N) : ↥coeffs :=
  ⟨twisted (shearPhase e) x y,coeffs.mul_mem (root_mem _) (phase_mem _ _ _)⟩

theorem entry_same (x y : ZMod N) : reduce (entry true x y) = reduce (entry false x y) := by
  have h : entry true x y = if Filtering.bit x && Filtering.bit y then
      -entry false x y else entry false x y := by
    apply Subtype.ext
    have hs := Filtering.sign_step x y
    unfold Bridge.sign at hs
    split <;> split at hs <;> first | exact hs | contradiction
  rw [h]
  split
  · rw [map_neg,neg]
  · rfl

theorem entry_ne (e : Bool) (x y : ZMod N) : reduce (entry e x y) ≠ 0 := by
  have t : entry e x y * entry e x y * entry e x y * entry e x y =
      (⟨ZMod.stdAddChar (4 • (x*y)),root_mem _⟩:↥coeffs) := by
    have h : shearPhase e (lowBit x) (lowBit y) ^ 4 = 1 := by
      unfold shearPhase
      have sq (z : ℂ) (hs : z^2 = -1) : z^4=1 := by
        rw [show (4:ℕ)=2*2 by decide,pow_mul,hs,neg_one_sq]
      split
      · cases e
        · exact sq _ (by simp [Complex.I_sq])
        · exact sq _ Complex.I_sq
      · exact one_pow _
    apply Subtype.ext
    change twisted _ x y * twisted _ x y * twisted _ x y * twisted _ x y = _
    rw [show ∀ a : ℂ, a*a*a*a=a^4 by intro;ring]
    unfold twisted
    rw [mul_pow,h,mul_one,← AddChar.map_nsmul_eq_pow]
  let s : ↥coeffs := ⟨ZMod.stdAddChar (-(4 • (x*y))),root_mem _⟩
  have one : entry e x y * entry e x y * entry e x y * entry e x y * s = 1 := by
    rw [t]
    apply Subtype.ext
    change ZMod.stdAddChar _ * ZMod.stdAddChar _ = 1
    rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  intro he
  have bad := congrArg reduce one
  simp only [map_mul,he,zero_mul,map_one] at bad
  exact zero_ne_one bad

end OrderFour.Reduction
