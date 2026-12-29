import OrderFour.Visit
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

def AtLevel (S : Finset (Place N)) (r s : ℕ) :=
  ∀ j ∈ S, j.row.l=r ∧ j.row.r=s

omit [NeZero p] [NeZero q]

omit [NeZero N] in
theorem AtLevel.one (j : Place N) : AtLevel {j} j.row.l j.row.r :=
  fun _ e => by rw [mem_singleton.mp e];exact ⟨rfl,rfl⟩

omit [NeZero N] in
theorem AtLevel.swap (k : AtLevel U r s) : AtLevel (exchange U) s r := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  exact ⟨(k i hi).2,(k i hi).1⟩

omit [NeZero N] in
theorem AtLevel.many {I : Type} [Fintype I] (f : I → Place N)
    (h : ∀ i, (f i).row.l=r ∧ (f i).row.r=s) : AtLevel (family f) r s := by
  intro j hj
  obtain ⟨i,rfl⟩ := mem_family.mp hj
  exact h _

omit [NeZero N] in
theorem Agree.restrict (h : Agree H G H' G' S) (sub : U ⊆ S) :
    Agree H G H' G' U := fun _ hu => h _ (sub hu)

omit [NeZero N] in
theorem Agree.both (h : Agree H G H' G' U) (t : Agree H G H' G' V) :
    Agree H G H' G' (U ∪ V) := fun i hi => (mem_union.mp hi).elim (h i) (t i)

omit [NeZero N] in
theorem Agree.swap (h : Agree H G H' G' S) : Agree G H G' H' (exchange S) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  exact ⟨(h _ hi).2,(h _ hi).1⟩



theorem SectionAt.read (s0 : SectionAt p q a b A B e R T U)
    (low : AtLevel U r s) (same : Agree H G H' G' U) :
    SameBelow H H' r R T ∧ SameBelow G G' s R T := by
  have point (x) (hx : x ∈ R) (y) (hy : y ∈ T) :
      (∀ i : Fin a, i.val<r → (i ∈ H x y ↔ i ∈ H' x y)) ∧
      (∀ i : Fin b, i.val<s → (i ∈ G x y ↔ i ∈ G' x y)) := by
    obtain ⟨j,⟨hj,px,py⟩,_⟩ := s0.cover x hx y hy
    obtain ⟨l,m⟩ := same j hj
    rw [(low j hj).1] at l
    rw [(low j hj).2] at m
    exact ⟨l _ px _ py,m _ px _ py⟩
  exact ⟨fun x hx y hy => (point x hx y hy).1,fun x hx y hy => (point x hx y hy).2⟩

theorem SectionAt.write (s0 : SectionAt p q a b A B e R T U)
    (low : AtLevel U r s)
    (t : SameBelow H H' r R T) (u : SameBelow G G' s R T) :
    Agree H G H' G' U := by
  intro j hj
  obtain ⟨a,b⟩ := s0.region j hj
  rw [(low _ hj).1,(low _ hj).2]
  exact ⟨fun _ hx _ hy => t _ (a hx) _ (b hy),fun _ hx _ hy => u _ (a hx) _ (b hy)⟩

end OrderFour.Process
