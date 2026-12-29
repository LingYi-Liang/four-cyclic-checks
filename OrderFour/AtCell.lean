import OrderFour.Incidence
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
variable {H H' : Marks N a} {G G' : Marks N b}
variable {L K J : Log p q a b M A B e}

variable {n : ℕ} {sched : Fin n → Visit p q a b M A B e} {ids : List (Fin n)}
variable {z0 z1 : Place N}

omit [NeZero p] [NeZero q] [NeZero N] in
theorem select_vertical {I : Type} [Fintype I] [DecidableEq I]
    {F : ZMod N → I} {C : I → Finset (ZMod N)} {d : Wing N}
    (hi : z0 ∈ family (verticalFamily d u v C T F)) (at0 : z0.has x y) :
    z0=verticalFamily d u v C T F (F y) := by
  obtain ⟨i,rfl⟩ := mem_family.mp hi
  exact congrArg (verticalFamily d u v C T F) (mem_filter.mp at0.2).2.symm

omit [NeZero p] [NeZero q] [NeZero N] in
theorem select_horizontal {I : Type} [Fintype I] [DecidableEq I]
    {F : ZMod N → I} {C : I → Finset (ZMod N)} {d : Wing N}
    (hi : z0 ∈ family (horizontalFamily d u v C R F)) (at0 : z0.has x y) :
    z0=horizontalFamily d u v C R F (F x) := by
  obtain ⟨i,rfl⟩ := mem_family.mp hi
  exact congrArg (horizontalFamily d u v C R F) (mem_filter.mp at0.1).2.symm

include env in
theorem Signed.cell (step : Signed M A B e π ρ H G R T U V L)
    (old : z0 ∈ U) (new : z1 ∈ V) (at0 : z0.has x y) (at1 : z1.has x y) :
    (L=[] ∧ Lag z0 z1) ∨ (∃ d, L=[d] ∧ d.change.atCell x y ∧
      z0=d.prior x y ∧ z1=d.post x y) := by
  have reg := (step.action.sections env).1.region _ old
  have within : x ∈ R ∧ y ∈ T := ⟨reg.1 at0.1,reg.2 at0.2⟩
  cases step with
  | skipL h =>
    rw [mem_singleton.mp old,mem_singleton.mp new]
    exact Or.inl ⟨rfl,h.transit⟩
  | skipR h =>
    rw [mem_singleton.mp old,mem_singleton.mp new]
    exact Or.inl ⟨rfl,h.transit⟩
  | left h =>
    obtain ⟨i,rfl⟩ := mem_family.mp old
    obtain ⟨j,rfl⟩ := mem_family.mp new
    exact Or.inl ⟨rfl,h.band.transit env.op h.small j i⟩
  | right h =>
    obtain ⟨_,hi,rfl⟩ := mem_map.mp old
    obtain ⟨_,hj,rfl⟩ := mem_map.mp new
    obtain ⟨i,rfl⟩ := mem_family.mp hi
    obtain ⟨j,rfl⟩ := mem_family.mp hj
    exact Or.inl ⟨rfl,h.band.transit env.oq h.small j i⟩
  | cut h =>
    exact Or.inr ⟨_,rfl,within,select_vertical old at0,select_horizontal new at1⟩
  | restore h =>
    exact Or.inr ⟨_,rfl,within,select_horizontal old at0,select_vertical new at1⟩

theorem Signed.within (step : Signed M A B e π ρ H G R T U V L)
    (d : Visit p q a b M A B e) (hit : d ∈ L) :
    d.change.rows=R ∧ d.change.cols=T := by
  cases step with
  | cut _ => rw [List.mem_singleton.mp hit];exact ⟨rfl,rfl⟩
  | restore _ => rw [List.mem_singleton.mp hit];exact ⟨rfl,rfl⟩
  | _ => simp at hit

theorem Signed.missed (step : Signed M A B e π ρ H G R T U V L)
    (map : ids.map sched=L) (miss : ¬(x ∈ R ∧ y ∈ T)) :
    visits sched ids x y=[] := by
  by_contra k
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ k
  have hit := List.mem_filter.mp hi
  have mk : (sched i).change.atCell x y := of_decide_eq_true hit.2
  obtain ⟨a,b⟩ := step.within _ (map ▸ List.mem_map_of_mem hit.1)
  apply miss
  rw [← a,← b]
  exact mk

end OrderFour.Process
