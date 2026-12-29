import OrderFour.Realize
import Mathlib.Data.Fintype.Sum

/- A stopping node is a disjoint union of two valid parts. The
two one-axis samplers can have different multiplicities. Repeat
each sampler by the multiplicity of the other. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Histories
open Finset
variable {p u : ℕ} {a : Trace p} {A B M : Word p → ℕ}

def Samples.combine (r : Samples p a u A) (s : Samples p a u B)
    (sum : ∀ z, digits a <:+ z → M z=A z+B z) : Samples p a u M := by
  let I := (Fin s.copies × Fin r.size) ⊕ (Fin r.copies × Fin s.size)
  let T : I → Conditional p := Sum.elim (fun i => r.tree i.2) (fun i => s.tree i.2)
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,fun i => T (e i),r.copies*s.copies,r.cop.mul_right s.cop,?_,?_⟩
  · intro i
    cases e i with
    | inl j => exact r.total j.2
    | inr j => exact s.total j.2
  · intro z hz
    refine (Equiv.sum_comp e (fun i => (T i).count z)).trans ?_
    unfold T
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [Sum.elim_inl,Sum.elim_inr,r.reproduce _ hz,s.reproduce _ hz,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sum z hz]
    ring

end OrderFour.Histories
