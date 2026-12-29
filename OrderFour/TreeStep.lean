import OrderFour.BranchRead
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

open Selections
variable {X : Finset ↥A}

include env in
theorem Signed.classify (st : Signed M A B e π ρ H G R T U V L)
    (member : z0 ∈ U) (c : overColumn X y z0) :
    (L=[] ∧ (Reads (localPlan A π H y) X y V z0.row.l z0.row.r ∨
      Reads (localPlan A ρ G y) X y (exchange V) z0.row.r z0.row.l)) ∨
    (∃ d, L=[d] ∧ d.r=z0.row.l ∧ d.s=z0.row.r ∧ ∀ x ∈ X, d.change.atCell x.val y) := by
  obtain ⟨l,r⟩ := (st.action.sections env).1.region z0 member
  have hit (x) (hx : x ∈ X) : x.val ∈ R ∧ y ∈ T := ⟨l (c.1 _ hx),r c.2⟩
  cases st with
  | skipL h off =>
    rw [mem_singleton.mp member] at c ⊢
    exact Or.inl ⟨rfl,Or.inl (h.read env off c)⟩
  | skipR h off =>
    rw [mem_singleton.mp member] at c ⊢
    rw [exchange,map_singleton]
    exact Or.inl ⟨rfl,Or.inr (h.read env.swap off c)⟩
  | left h on => exact Or.inl ⟨rfl,Or.inl (read_line on member c)⟩
  | right h on =>
    obtain ⟨m,hm,rfl⟩ := mem_map.mp member
    rw [exchange_twice]
    exact Or.inl ⟨rfl,Or.inr (read_line on hm (show overColumn X y m from c))⟩
  | cut h =>
    obtain ⟨i,rfl⟩ := mem_family.mp member
    exact Or.inr ⟨_,rfl,rfl,rfl,hit⟩
  | restore h =>
    obtain ⟨i,rfl⟩ := mem_family.mp member
    exact Or.inr ⟨_,rfl,rfl,rfl,hit⟩

def Initial (sched : Fin n → Visit p q a b M A B e) (ids : List (Fin n)) (y : ZMod N)
    (choose : ↥A → Fin n) (X : Finset ↥A) :=
  ∀ x ∈ X, ∃ tail, visits sched ids x.val y=choose x::tail

omit [NeZero p] [NeZero q] in
theorem Initial.smaller {choose : ↥A → Fin n} (h : Initial sched ids y choose X)
    {Y : Finset ↥A} (sub : Y ⊆ X) : Initial sched ids y choose Y := fun x hx => h x (sub hx)

omit [NeZero p] [NeZero q] in
theorem Initial.same {choose : ↥A → Fin n} {i} (h : Initial sched (i::ids) y choose X)
    (all : ∀ x ∈ X, (sched i).change.atCell x.val y) : ∀ x ∈ X, choose x=i := by
  intro x hx
  obtain ⟨t,eq⟩ := h x hx
  rw [visits_cons (all _ hx)] at eq
  exact (List.cons.inj eq).1.symm

def Opening (π : ZMod N →+* ZMod (p^a)) (ρ : ZMod N →+* ZMod (q^b))
    (H : Marks N a) (G : Marks N b) (sched : Fin n → Visit p q a b M A B e)
    (y : ZMod N) (choose : ↥A → Fin n) (X : Finset ↥A) (z : Place N) :=
  OpeningTree (localPlan A π H y) (localPlan A ρ G y) choose
    (fun i => (sched i).r) (fun i => (sched i).s) X z.row.l z.row.r

end OrderFour.Process
