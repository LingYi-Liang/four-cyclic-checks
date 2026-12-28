import OrderFour.Spectral

/- Before reduction modulo N the fibre is an actual set of integers.
Equal residues would give equal rows. A left inverse constructed from
orthogonality rules this out without a distinctness assumption. -/
set_option autoImplicit false
namespace OrderFour.Line
open Finset

variable {N : ℕ} [NeZero N]

def gram (S : Finset ℕ) (B : Finset (ZMod N)) : Prop :=
  ∀ y ∈ B, ∀ z ∈ B, (∑ n ∈ S, ZMod.stdAddChar ((n : ZMod N)*(y-z))) =
     if y = z then (B.card:ℂ) else 0

variable {S : Finset ℕ} {B : Finset (ZMod N)}

theorem gram.card (h : gram S B) (hb : B.Nonempty) : S.card = B.card := by
  obtain ⟨y,hy⟩ := hb
  simpa [AddChar.map_zero_eq_one] using h y hy y hy

theorem gram.injective (h : gram S B) (hb : B.Nonempty) :
    Set.InjOn (fun n : ℕ => (n : ZMod N)) S := by
  classical
  let e : ↥S ≃ ↥B := Fintype.equivOfCardEq (by simpa using h.card hb)
  let P : Matrix S S ℂ := fun i j => ZMod.stdAddChar ((j.val:ZMod N) * (e i).val)
  let Q : Matrix S S ℂ := fun j i => ZMod.stdAddChar (-((j.val:ZMod N) * (e i).val))
  have nz : (B.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hb).ne'
  have unit : P * ((B.card:ℂ)⁻¹ • Q) = 1 := by
    rw [Matrix.mul_smul]
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.one_apply]
    have eq : (∑ k, P i k * Q k j) =
        ∑ n ∈ S, ZMod.stdAddChar ((n:ZMod N)*((e i).val-(e j).val)) := by
      rw [← Finset.sum_coe_sort S]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [P,Q]
      rw [← AddChar.map_add_eq_mul,mul_sub,sub_eq_add_neg]
    rw [eq,h _ (e i).property _ (e j).property]
    by_cases he : i=j
    · simp [he,nz]
    · have ne : (e i).val ≠ (e j).val := fun t => he (e.injective (Subtype.ext t))
      simp [he,ne]
  have rev : ((B.card:ℂ)⁻¹ • Q) * P = 1 := mul_eq_one_comm.mp unit
  intro u hu v hv eq
  let i : ↥S := ⟨u,hu⟩
  let j : ↥S := ⟨v,hv⟩
  have same (k) : P k i = P k j := by
    change (u:ZMod N) = v at eq
    simp only [P,i,j,eq]
  by_contra bad
  have ne : i ≠ j := fun e => bad (congrArg Subtype.val e)
  have contra : (1 : Matrix S S ℂ) i i = (1 : Matrix S S ℂ) i j := by
    rw [← rev,Matrix.mul_apply,Matrix.mul_apply]
    exact sum_congr rfl fun a _ => by rw [same]
  simp [ne] at contra

theorem gram.spectral (h : gram S B) (hb : B.Nonempty) :
    Spectral (S.image (fun n : ℕ => (n : ZMod N))) B := by
  have inj := h.injective hb
  have size := (card_image_of_injOn inj).trans (h.card hb)
  refine ⟨card_pos.mp (size.symm ▸ card_pos.mpr hb),size,?_⟩
  intro y hy z hz ne
  rw [sum_image inj]
  exact (h y hy z hz).trans (if_neg ne)

end OrderFour.Line
