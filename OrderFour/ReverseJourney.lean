import OrderFour.ActionSymmetry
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
variable (step : Action M A B e π ρ R T U V)

omit [NeZero p] [NeZero q] [NeZero N] in
theorem inverse_update (D : Disjoint V (S \ U)) (sub : U ⊆ S) :
    mirror U ∪ (mirror (V ∪ (S \ U)) \ mirror V)=mirror S := by
  unfold mirror
  rw [← Finset.map_sdiff,← map_union]
  have rem : (V ∪ (S \ U)) \ V=S \ U := by
    ext x
    simp only [mem_sdiff,mem_union]
    have b : x ∈ V → x ∉ S \ U := fun h => disjoint_left.mp D h
    rw [mem_sdiff] at b
    tauto
  rw [rem,union_sdiff_of_subset sub]

include env in
theorem Journey.reverse (h : Stage p q a b A B e S)
    (path : Journey M A B e π ρ S Z) :
    Journey M B A e π ρ (mirror Z) (mirror S) := by
  induction path with
  | start => exact .start
  | @more Z U V R T prev st sub ih =>
    have clear := (st.apply_to env (prev.valid env h) sub).2
    have inc : mirror V ⊆ mirror (V ∪ (Z \ U)) := map_subset_map.mpr subset_union_left
    have act : Journey M B A e π ρ (mirror (V ∪ (Z \ U)))
        (mirror U ∪ (mirror (V ∪ (Z \ U)) \ mirror V)) :=
      .more .start (st.reverse env) inc
    rw [inverse_update clear sub] at act
    exact act.trans ih

omit [NeZero p] [NeZero q] in
theorem SectionAt.mirror_stage (h : Stage p q a b A B e S)
    (sp : Spectral A B) (eq : N=4*M) : Stage p q a b B A e (mirror S) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact (h.legal _ hi).mirror sp eq
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact ⟨(h.region _ hi).2,(h.region _ hi).1⟩
  intro y hy x hx
  obtain ⟨i,⟨hi,u,v⟩,only⟩ := h.cover x hx y hy
  refine ⟨i.turn,⟨mem_map.mpr ⟨i,hi,rfl⟩,v,u⟩,?_⟩
  rintro j ⟨hj,m⟩
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
  exact congrArg Place.turn (only k ⟨hk,m.2,m.1⟩)

end OrderFour.Process
