import OrderFour.AdjacentProper
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}


variable (t : Interior M A B D e P Q f π ρ j k)






variable {t}

variable (v : Unseparated t i x z y)
include v

theorem Unseparated.support : ConstantSupport t i x z y (P i) := by
  refine ⟨v.group,rfl,v.hx,v.hz,v.hy,v.diff,v.covers,v.left,v.right,?_⟩
  intro a ha b hb
  obtain ⟨ma,ca⟩ := mem_filter.mp ha
  obtain ⟨mb,cb⟩ := mem_sdiff.mp hb
  exact v.fixed a ma b mb (fun same => cb (mem_filter.mpr ⟨mb,same.symm.trans ca⟩))

variable [Fintype ι] (hp : 2<p) (hq : 2<q) (red : t.Reduced) (only : noWhole t i)
include hp hq red only

theorem Unseparated.move : Move M A B D e P Q i π ρ j k := by
  let D₀ := fun u s => panel t i x z u s
  have nonneg (u s) : 0≤D₀ u s := by
    unfold D₀ panel orbit Interior.coeff groupWeight
    apply sum_nonneg
    intro m _
    rw [Rect.weight,same_sign t.eq e v.like,sign_square,mul_one]
    split <;> omega
  have main : 0<D₀ 0 0 := by
    have e : D₀ 0 0=t.coeff x z (t.key i) := by simp [D₀,panel,orbit]
    rw [e,t.single red (v.group.2.2 v.hx) v.left v.right v.group v.hx,
      same_weight t v.hx v.hz v.like]
    exact_mod_cast card_pos.mpr (t.partition.sat i).nt
  have add : Additive D₀ :=
    t.additive (v.group.2.2 v.hx) (v.group.2.2 v.hz) v.left v.right (t.key i)
  have find (u s) (l : u=0 ∨ s=0) (pos : 0<D₀ u s) :
      ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧ P m=P i := by
    by_contra! no
    apply pos.ne'
    apply t.absent (v.group.2.2 v.hx) v.left v.right
    intro m g eq h _
    exact no m g eq (v.nearby hp hq g (only m g u s eq) h l red eq)
  apply v.support.move red hp hq
  exact (add.positive nonneg 0 0 main).imp
    (fun f u => find u 0 (Or.inr rfl) (f _)) (fun f s => find 0 s (Or.inl rfl) (f _))

end OrderFour.Advance
