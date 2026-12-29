import OrderFour.Ledger
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool}
open scoped Classical

variable {f : ↥A → ↥B → Bool}

def Ledger.highCover (c : Ledger M A B e f) (sp : Spectral A B) (eq : N=4*M) (odd : Odd M)
    (two : B.card%4=2) : Direct.Cover A B e f := by
  let S := c.whereType true
  let enum := (Fintype.equivFin (↥S)).symm
  refine ⟨Fintype.card (↥S),fun i => (c.step (enum i).val).rows,fun i => (c.step (enum i).val).cols,
    fun i => c.coef (enum i).val,?_,?_⟩
  · intro i
    have dir := (mem_filter.mp (enum i).property).2
    exact (c.step _).gate.panel sp eq odd two (of_decide_eq_true dir)
  · intro x y
    have target := c.account sp eq odd two x y true
    rw [← sum_coe_sort (c.whereType _),← Equiv.sum_comp enum] at target
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) target
    unfold Change.atCell
    split_ifs <;> rfl

def Ledger.lowCover (c : Ledger M A B e f) (sp : Spectral A B) (eq : N=4*M) (odd : Odd M)
    (two : B.card%4=2) : Direct.Cover B A e (Direct.rev f) := by
  let S := c.whereType false
  let enum := (Fintype.equivFin (↥S)).symm
  refine ⟨Fintype.card (↥S),fun i => (c.step (enum i).val).cols,fun i => (c.step (enum i).val).rows,
    fun i => c.coef (enum i).val,?_,?_⟩
  · intro i
    have d : ¬ ByLow (c.step (enum i).val).cols (c.step (enum i).val).cg :=
      of_decide_eq_false (mem_filter.mp (enum i).property).2
    have g := (c.step (enum i).val).gate
    have low := (g.directions sp eq odd).resolve_right d
    exact (g.reverse sp eq).panel sp.symm eq odd (by rw [sp.2.1,two]) low
  · intro y x
    have target := c.account sp eq odd two x y false
    rw [← sum_coe_sort (c.whereType _),← Equiv.sum_comp enum] at target
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (target.trans ?_)
    · unfold Change.atCell
      split_ifs <;> first | rfl | tauto
    · simp [Direct.rev]

theorem Ledger.agree {g : ↥A → ↥B → Bool}
    (sp : Spectral A B) (eq : N=4*M) (odd : Odd M) (two : B.card%4=2)
    (front : Ledger M A B false f) (back : Ledger M A B true g) : f=g :=
  Direct.same_type eq sp (by rw [sp.2.1];omega)
    (front.highCover sp eq odd two) (front.lowCover sp eq odd two)
    (back.highCover sp eq odd two) (back.lowCover sp eq odd two)

end OrderFour.Changes
