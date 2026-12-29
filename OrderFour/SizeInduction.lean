import OrderFour.ColumnSizes
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {S U V Z : Finset (Place N)}
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {i : Fin p}
variable {ρ : ZMod N →+* ZMod (q^b)} {k : Fin b}
variable {f g : ZMod N → Bool}
variable (env : Setting p q a b M A B)

include env

theorem Action.sizes (st : Action M A B e π ρ R T U V) (old : Sizes p q U) :
    Sizes p q V := by
  cases st with
  | skipL h => exact h.sizes old
  | @skipR x y h =>
    have prev : Sizes q p {x} := by
      have t := sizes_swap.mp old
      rw [exchange,map_singleton] at t
      exact t
    have k := sizes_swap.mp (h.sizes prev)
    rw [exchange,map_singleton] at k
    exact k
  | left h => exact h.sizes old
  | right h => exact sizes_swap.mp (h.sizes (sizes_swap.mpr old))
  | cut h => exact h.double_size env old
  | restore h => exact h.halve_size env old

theorem Journey.sizes (path : Journey M A B e π ρ S U) (old : Sizes p q S) :
    Sizes p q U := by
  induction path with
  | start => exact old
  | more _ act sub ih =>
    intro i hi
    exact (mem_union.mp hi).elim (fun h => act.sizes env (fun _ m => ih _ (sub m)) _ h)
      (fun h => ih _ (mem_sdiff.mp h).1)

omit env [NeZero p] [NeZero q] [NeZero N] in
theorem origin_sizes (A B : Finset (ZMod N)) (p q a b : ℕ) :
    Sizes p q (origin p q a b A B) := by
  intro i hi
  obtain ⟨j,rfl⟩ := mem_family.mp hi
  exact ⟨0,le_rfl,0,le_rfl,Or.inl (show ({j.val} : Finset (ZMod N)).card=p^0*q^0 by simp)⟩

theorem Journey.final_size (path : Journey M A B e π ρ
    (origin p q a b A B) (mirror (origin p q a b B A))) :
    ∃ u ≤ a, ∃ v ≤ b, B.card=2*(p^u*q^v) := by
  obtain ⟨x,hx⟩ := env.sp.1
  let i : ↥A := ⟨x,hx⟩
  have end0 := path.sizes env (origin_sizes _ _ _ _ _ _)
  have sz : Sized p q a b B.card := end0 (beginAt p q a b B A i).turn
    (mem_map.mpr ⟨_,in_family _ i,rfl⟩)
  exact sz.even env.op env.oq (by have := env.two;omega)

end OrderFour.Process
