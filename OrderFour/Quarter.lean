import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.LinearCombination

/- Sum the two off-colour identities and the equal-colour identity
   on one fixed low row bit. R and S denote the two higher-bit halves
   in this row class. C,D are the two high bits at column low bit 0.
   E consists of all columns with low bit 1. -/
set_option autoImplicit false
namespace OrderFour.Quarter
open Finset

variable {K : Type*} [Field K] [CharZero K]

theorem integralQuarter (m : ℕ) (z : K) (int : IsIntegral ℤ z)
    (four : 4 * z = (m:K)) : 4 ∣ m := by
  let q : ℚ := m / 4
  have lift : algebraMap ℚ K q = z := by
    simp only [q, map_div₀, map_natCast, map_ofNat]
    apply (div_eq_iff (by norm_num : (4:K) ≠ 0)).mpr
    rw [← four, mul_comm]
  have iq : IsIntegral ℤ q := (isIntegral_algebraMap_iff
    (R:=ℤ) (A:=ℚ) (B:=K) (algebraMap ℚ K).injective).mp (by rwa [lift])
  obtain ⟨d,hd⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral iq
  have h : (d:ℚ) = (m:ℚ)/4 := by simpa [q] using hd
  have hz : (m:ℤ) = 4*d := by
    have hq : (m:ℚ) = 4*d := by rw [h]; ring
    exact_mod_cast hq
  apply Int.natCast_dvd_natCast.mp
  exact ⟨d,by exact_mod_cast hz⟩

theorem balance {I J : Type*} (R S : Finset I) (C D E : Finset J)
    (Z : I → J → K) (m : ℕ)
    (acol : ∀ y ∈ C, ∑ x ∈ R, Z x y = ∑ x ∈ S, Z x y)
    (bcol : ∀ y ∈ D, ∑ x ∈ R, Z x y = ∑ x ∈ S, Z x y)
    (ecol : ∀ y ∈ E, ∑ x ∈ R, Z x y = ∑ x ∈ S, Z x y)
    (row : ∀ x ∈ R, ∑ y ∈ C, Z x y = ∑ y ∈ D, Z x y)
    (same : (∑ x ∈ R, ((∑ y ∈ C, Z x y) + (∑ y ∈ D, Z x y) + ∑ y ∈ E, Z x y)) +
      (∑ x ∈ S, ((∑ y ∈ C, Z x y) + (∑ y ∈ D, Z x y) - ∑ y ∈ E, Z x y)) = (m:K))
    (int : ∀ x ∈ R, ∀ y ∈ C, IsIntegral ℤ (Z x y)) : 4 ∣ m := by
  have band (L : Finset J) (h : ∀ y ∈ L, ∑ x ∈ R, Z x y = ∑ x ∈ S, Z x y) :
      ∑ x ∈ R, ∑ y ∈ L, Z x y = ∑ x ∈ S, ∑ y ∈ L, Z x y := by
    rw [sum_comm, sum_comm (s:=S)]
    exact sum_congr rfl h
  have h := sum_congr (s₁:=R) rfl row
  apply integralQuarter m (∑ x ∈ R, ∑ y ∈ C, Z x y)
    (IsIntegral.sum _ fun x hx => IsIntegral.sum _ (int x hx))
  simp only [sum_add_distrib, sum_sub_distrib] at same
  rw [← band C acol, ← band D bcol, ← band E ecol, ← h] at same
  linear_combination same

end OrderFour.Quarter
