import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/- Column orthogonality on actual finite subsets, the unnormalised
test for a square Fourier matrix. No restriction on the quotient N / m. -/
set_option autoImplicit false
namespace OrderFour

def Spectral {N : ℕ} [NeZero N] (A B : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ A.card = B.card ∧
    ∀ ξ ∈ B, ∀ η ∈ B, ξ ≠ η →
      ∑ x ∈ A, ZMod.stdAddChar (x * (ξ - η)) = 0

def Tiles {N : ℕ} [NeZero N] (A T : Finset (ZMod N)) : Prop :=
  ∀ x : ZMod N, ∃! z : {a // a ∈ A} × {t // t ∈ T}, z.1.val + z.2.val = x

variable {N : ℕ} [NeZero N] {A B T : Finset (ZMod N)}

noncomputable def mask (B : Finset (ZMod N)) (t : ZMod N) : ℂ :=
  ∑ x ∈ B, ZMod.stdAddChar (x * t)

theorem Spectral.symm (hp : Spectral A B) : Spectral B A := by
  classical
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using hp.2.1)
  let P : Matrix A A ℂ := fun i j => ZMod.stdAddChar (j.val * (e i).val)
  let Q : Matrix A A ℂ := fun j i => ZMod.stdAddChar (-(j.val * (e i).val))
  have hn : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hp.1).ne'
  have right : P * ((A.card : ℂ)⁻¹ • Q) = 1 := by
    rw [Matrix.mul_smul]
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.one_apply]
    have h : (∑ k, P i k * Q k j) = mask A ((e i).val - (e j).val) := by
      unfold mask
      rw [← Finset.sum_coe_sort A]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [P,Q]
      rw [← AddChar.map_add_eq_mul,mul_sub,sub_eq_add_neg]
    rw [h]
    split
    next eq =>
      subst j
      simp [mask,AddChar.map_zero_eq_one,hn]
    next ne =>
      have bad : (e i).val ≠ (e j).val := fun eq => ne (e.injective (Subtype.ext eq))
      change (A.card : ℂ)⁻¹ * (∑ k ∈ A, _) = 0
      rw [hp.2.2 _ (e i).property _ (e j).property bad,mul_zero]
  have left : (A.card : ℂ)⁻¹ • Q * P = 1 := mul_eq_one_comm.mp right
  rw [Matrix.smul_mul] at left
  refine ⟨Finset.card_pos.mp (hp.2.1 ▸ Finset.card_pos.mpr hp.1),hp.2.1.symm,?_⟩
  intro i hi j hj ne
  let u : A := ⟨i,hi⟩
  let v : A := ⟨j,hj⟩
  have diff : v ≠ u := fun eq => ne (congrArg Subtype.val eq.symm)
  have h := congrArg (fun W : Matrix A A ℂ => W v u) left
  change ((A.card : ℂ)⁻¹ • (Q * P)) v u = (1 : Matrix A A ℂ) v u at h
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.one_apply,if_neg diff] at h
  have h0 : (∑ k, Q v k * P k u) = 0 :=
    (mul_eq_zero.mp h).resolve_left (inv_ne_zero hn)
  rw [← Finset.sum_coe_sort,← h0]
  symm
  apply Fintype.sum_equiv e
  intro k
  dsimp only [Q,P,u,v]
  rw [← AddChar.map_add_eq_mul,mul_sub,sub_eq_add_neg,add_comm, mul_comm j, mul_comm i]

end OrderFour
