import OrderFour.Opening
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {a : Trace p} {b : Trace q}
variable [DecidableEq X] {pol f : X → Bool}

/-- Construct a partition, making one continuation choice per
reachable node rather than one potentially different choice at
each occurrence of that node. -/
theorem Opening.refine (o : Opening P Q u v pol f) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (cp : Nat.Coprime p q) (op : Odd p) (oq : Odd q) :
    ∃ ans : X → Trace p × Trace q, ∀ x,
      let w := (ans x).1
      let z := (ans x).2
      Reach P.seq Q.seq u v 2 w z ∧ StopsAt P Q w z f (pol x) ∧
      x ∈ current P Q w z ∧ ∀ t ∈ current P Q w z, ans t=ans x := by
  choose out ok using o.settle hp hq cp op oq
  let key := fun x => (o.l x,o.r x)
  have occ (x : X) : ∃ y, key y=key x := ⟨x,rfl⟩
  let rep := fun x => Classical.choose (occ x)
  have same (x : X) : key (rep x)=key x := Classical.choose_spec (occ x)
  have stable (x y) (e : key y=key x) : rep y=rep x := by
    unfold rep
    congr 1
    exact congrArg (fun k => fun z => key z=k) e
  have mem (x : X) : x ∈ current P Q (o.l (rep x)) (o.r (rep x)) := by
    exact (show x ∈ current P Q (key (rep x)).1 (key (rep x)).2 from by
      rw [same];exact o.own x)
  refine ⟨fun x => out (rep x) x,fun x => ?_⟩
  obtain ⟨h1,h2,h3,le,flat⟩ := ok (rep x) x (mem x)
  refine ⟨h1,h2,h3,fun t ht => ?_⟩
  have e := o.same _ t (le ht)
  have ke : key t = key x := (show key t = key (rep x) from Prod.ext e.1 e.2.1).trans (same x)
  change out (rep t) t=out (rep x) x
  rw [stable x t ke]
  exact flat t ht

variable {Y : Type*} {α : X → Atoms.Stream p} {β : X → Atoms.Stream q}

def population (α : X → Atoms.Stream p) (β : X → Atoms.Stream q)
    (ans : Y → X → Trace p × Trace q) (y : Y) (x : X) :=
  bucket α β (digits (ans y x).1) (digits (ans y x).2)

/-- From the first splits for all columns to all inputs of the
common-refinement argument. -/
theorem build_stops (hp : 3 ≤ p) (hq : 4 < q) (cp : Nat.Coprime p q) (op : Odd p) (oq : Odd q)
    (α : X → Atoms.Stream p) (β : X → Atoms.Stream q)
    (L R : Y → X → Finset ℕ) (polar : X → Y → Bool) (f : X → Bool)
    (start : ∀ y, Opening ⟨α,L y⟩ ⟨β,R y⟩ u v (fun x => polar x y) f) :
    ∃ (cuts : OrderFour.Uniform.Cuts X Y) (m : Model p q u v cuts), m.present polar f := by
  choose ans good using fun y => (start y).refine hp (by omega) cp op oq
  let cuts := population α β ans
  let m : Model p q u v cuts := {
    α := α
    β := β
    a := fun x y => (ans y x).1
    b := fun x y => (ans y x).2
    H := Reach α β u v 2
    data := readings α β u v 2 (by omega) hq (by decide) le_rfl cp
    reached := fun x y => (good y x).1
    own := fun x y => (good y x).2.2.1
    flat := by
      intro x y z hz
      have h := (good y x).2.2.2 z hz
      unfold cuts population
      rw [h]
    whole := fun _ _ => rfl
  }
  refine ⟨cuts,m,fun x y e => (good y x).2.1.1 e,fun x y e => ?_⟩
  rcases (good y x).2.1.2 e with same | ⟨left,right,paired⟩
  · exact Or.inl fun z hz => same z hz x (m.own x y)
  · exact Or.inr ⟨⟨left,right⟩,paired⟩

end OrderFour.Selections
