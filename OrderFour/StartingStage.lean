import OrderFour.ReachDepth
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

def beginAt (p q a b : ℕ) (A B : Finset (ZMod N)) (y : ↥B) : Place N :=
  ⟨⟨0,0,A,A⟩,⟨a,b,around p q a b B y.val,{y.val}⟩⟩

def origin (p q a b : ℕ) (A B : Finset (ZMod N)) :=
  family (beginAt p q a b A B)

omit [NeZero p] [NeZero q] [NeZero N] in
theorem begin_inj (p q a b : ℕ) (A B : Finset (ZMod N)) :
    Function.Injective (beginAt p q a b A B) := by
  intro i j e
  have h : ({i.val} : Finset (ZMod N))={j.val} := congrArg (fun t => t.col.pts) e
  exact Subtype.ext (singleton_inj.mp h)

omit [NeZero p] [NeZero q] [NeZero N] in
theorem top_root (p q : ℕ) (A : Finset (ZMod N)) : Root p q 0 0 A A := by
  refine ⟨Subset.rfl,fun _ _ _ hy => iff_of_true hy ?_⟩
  simp [Same]

omit [NeZero p] [NeZero q] [NeZero N] in
theorem around_self (p q r s : ℕ) (hx : x ∈ A) : x ∈ around p q r s A x :=
  mem_filter.mpr ⟨hx,by simp [Same]⟩

include env

omit [NeZero p] [NeZero q] in
theorem Setting.start (e : Bool) : Stage p q a b A B e (origin p q a b A B) := by
  have t := Rect.start env.sp (twisted (shearPhase e))
  refine section_family _ ?_ (fun i => ⟨Subset.rfl,singleton_subset_iff.mpr i.property⟩) t.cover
  intro i
  exact ⟨⟨Subset.rfl,top_root _ _ _⟩,
    ⟨singleton_subset_iff.mpr (around_self _ _ _ _ i.property),root_around _ _ _ _ _ _⟩,
    Nat.zero_add _,Nat.zero_add _,t.sat i⟩

omit [NeZero p] [NeZero q] in
theorem Setting.standard : Admissible env.eq (origin p q a b A B) := by
  intro m hm _
  obtain ⟨i,rfl⟩ := mem_family.mp hm
  change 2 ∣ A.card
  rw [env.sp.2.1]
  have := env.two
  omega

theorem Setting.finish (π : ZMod N →+* ZMod (p^a)) (ρ : ZMod N →+* ZMod (q^b))
    (e : Bool) :
    ∃ S, Journey M A B e π ρ (origin p q a b A B) S ∧
      Least M A B e π ρ S ∧ Admissible env.eq S := by
  obtain ⟨S,w,lo⟩ := reachable_least env (env.start e) π ρ
  exact ⟨S,w,lo,w.colours env env.standard⟩

end OrderFour.Process
