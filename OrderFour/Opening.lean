import OrderFour.Extension
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {a : Trace p} {b : Trace q}
variable {g f pol : X → Bool}

/-- A path before the first binary change. Each step reads a fixed
letter or a digit tested on every object of the current population.
There are no input cardinalities, sampler counts or predecessor rules. -/
inductive Walk (P : Plan X p) (Q : Plan X q) : Trace p → Trace q → Prop
  | root : Walk P Q [] []
  | lp {a b i} (h : Walk P Q a b) (fixed : Fixed P.seq Q.seq a b i) :
      Walk P Q ((i,false)::a) b
  | lq {a b j} (h : Walk P Q a b) (fixed : Fixed Q.seq P.seq b a j) :
      Walk P Q a ((j,false)::b)
  | bp {a b i} (h : Walk P Q a b) (test : Active P (current P Q a b) a.length) :
      Walk P Q ((i,true)::a) b
  | bq {a b j} (h : Walk P Q a b) (test : Active Q (current Q P b a) b.length) :
      Walk P Q a ((j,true)::b)

theorem Walk.seed (path : Walk P Q a b) (hp : 3≤p) (hq : 3≤q) (cp : Nat.Coprime p q)
    (base : Mutual P Q univ 0 0 u v g f) : Seed P Q u v a b g f := by
  induction path with
  | root =>
    have eq : current P Q [] [] = univ := root_bucket _ _
    have h : Two P Q u v [] [] g := by
      refine ⟨Nat.zero_le _,Nat.zero_le _,?_⟩
      rw [eq];exact base.good
    refine ⟨.root (h.local_data (by omega) (by omega) cp),h,?_⟩
    rw [AtPair,eq];exact base
  | lp _ fix ih =>
    have a := ih.two.skip (by omega) fix
    exact ih.lift (.ls ih.past fix (a.local_data (by omega) (by omega) cp)) a
  | lq _ fix ih =>
    have a := ih.swap.two.skip (by omega) fix
    exact (ih.swap.lift (.ls ih.swap.past fix (a.local_data (by omega) (by omega) cp.symm)) a).swap
  | bp _ act ih =>
    have a := fun i => ih.two.split act i
    exact ih.lift (.lb ih.past (fun i => (a i).local_data (by omega) (by omega) cp) _) (a _)
  | bq _ act ih =>
    have a := fun i => ih.swap.two.split act i
    exact (ih.swap.lift (.lb ih.swap.past
      (fun i => (a i).local_data (by omega) (by omega) cp.symm) _) (a _)).swap

def label (pol f : X → Bool) (x : X) := pol x && f x

/-- A single column's two halves and first stops. All earlier
readings of the two parts are reconstructed by Walk.seed. -/
structure Opening (P : Plan X p) (Q : Plan X q) (u v : ℕ) (pol f : X → Bool) where
  group : X → Bool
  base : Mutual P Q univ 0 0 u v group (label pol f)
  l : X → Trace p
  r : X → Trace q
  path : ∀ x, Walk P Q (l x) (r x)
  own : ∀ x, x ∈ current P Q (l x) (r x)
  same : ∀ x y, y ∈ current P Q (l x) (r x) →
    l y=l x ∧ r y=r x ∧ pol y=pol x
  low : ∀ x, pol x=false → group x=f x

variable [DecidableEq X]

omit [NeZero p] [NeZero q] [DecidableEq X] in
theorem Seed.relabel {t : X → Bool} (s : Seed P Q u v a b g f)
    (eq : ∀ x ∈ current P Q a b, f x=t x) :
    Seed P Q u v a b g t := by
  have m := s.agree
  unfold AtPair at m
  refine ⟨s.past,s.two,m.good,m.beforeL,m.beforeR,?_⟩
  intro x hx y hy ne l r
  obtain ⟨e,w,z⟩ := m.pair _ hx _ hy ne l r
  exact ⟨(eq x hx).symm.trans (e.trans (eq y hy)),w,z⟩

def StopsAt (P : Plan X p) (Q : Plan X q) (a : Trace p) (b : Trace q) (f : X → Bool)
    (t : Bool) :=
  (t=false → (OrderFour.Uniform.zeros f (current P Q a b)).card%2=1) ∧
    (t=true → Finished P Q a b f)

theorem Opening.settle (o : Opening P Q u v pol f) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (cp : Nat.Coprime p q) (op : Odd p) (oq : Odd q) (x : X) :
    let s := current P Q (o.l x) (o.r x)
    ∃ ans : X → Trace p × Trace q, ∀ y ∈ s,
      let w := (ans y).1
      let z := (ans y).2
      Reach P.seq Q.seq u v 2 w z ∧ StopsAt P Q w z f (pol y) ∧
      y ∈ current P Q w z ∧ current P Q w z ⊆ s ∧
      ∀ t ∈ current P Q w z, ans t=ans y := by
  have first := (o.path x).seed hp hq cp o.base
  dsimp only
  cases e : pol x with
  | false =>
    have eq : OrderFour.Uniform.zeros f (current P Q (o.l x) (o.r x)) =
        OrderFour.Uniform.zeros o.group (current P Q (o.l x) (o.r x)) := by
      apply filter_congr
      intro y hy
      rw [o.low y ((o.same x y hy).2.2.trans e)]
    have odd := first.two.zero_odd op oq
    rw [← eq] at odd
    refine ⟨fun _ => (o.l x,o.r x),fun y hy => ⟨first.past,⟨fun _ => odd,?_⟩,hy,Subset.rfl,
      fun _ _ => rfl⟩⟩
    simp [(o.same x y hy).2.2,e]
  | true =>
    have hi : Seed P Q u v (o.l x) (o.r x) o.group f :=
      first.relabel (fun y hy => by simp [label,(o.same x y hy).2.2,e])
    obtain ⟨ans,h⟩ := finish_high hp hq cp hi
    refine ⟨ans,fun y hy => ?_⟩
    obtain ⟨ha,hb,rest⟩ := h y hy
    exact ⟨ha,⟨by simp [(o.same x y hy).2.2,e],fun _ => hb⟩,rest⟩

end OrderFour.Selections
