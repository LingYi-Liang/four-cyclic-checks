import OrderFour.FirstChange
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Tiling.Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

open Histories Atoms Tiling
variable {D W : Finset (Cyclic p q a b)}
variable {c t : Cyclic p q a b → Bool}
variable {H H' : Cyclic p q a b → Cyclic p q a b → Finset (Fin a)}
variable {G G' : Cyclic p q a b → Cyclic p q a b → Finset (Fin b)}
variable {τ : Perms p} {σ : Perms q}


variable {x z : ↥A} {y w : ↥B}

variable {f' : ↥B → ↥A → Bool}
variable {l' : ↥B → ↥A → Finset (Fin a)} {r' : ↥B → ↥A → Finset (Fin b)}

theorem transpose_live (le : ∀ i j, l' j i=OrderFour.Pure.flip (l i j))
    (re : ∀ i j, r' j i=OrderFour.Pure.flip (r i j)) :
    y.val ∈ Live h A B l r τ σ x.val ↔
    x.val ∈ Live h B A l' r' (invTests τ) (invTests σ) y.val := by
  rw [Live.test,Live.test,le,re,← line_reverse (lettersP h) τ,
    ← line_reverse (lettersQ h) σ,← read_flip (lettersP h) (invTests τ) y.val x.val,
    ← read_flip (lettersQ h) (invTests σ) y.val x.val,OrderFour.Pure.flip_flip,
    OrderFour.Pure.flip_flip]

theorem Stops.last (s : Single h e u v A B f l r) (t : Stops h e u v f' l' r')
    (le : ∀ i j, l' j i=OrderFour.Pure.flip (l i j))
    (re : ∀ i j, r' j i=OrderFour.Pure.flip (r i j)) (sp : Spectral B A) (two : A.card%4=2) :
    Last s (t.single sp two) := by
  intro τ σ j x z ne ok ok'
  have a := (transpose_live (x:=x) (y:=j) le re).mp ok
  have b := (transpose_live (x:=z) (y:=j) le re).mp ok'
  obtain ⟨hx,hy⟩ := t.inside j x
  have dest := (t.cut j x).cols_together t.sweep sp two hx hy
    (fun e => ne (Subtype.ext e)) a b
  exact t.dual _ _ _ dest.1

/-- A description entirely before choosing any filter permutations.
There is one such schedule for each of the two sign matrices. -/
structure Schedule (h : Primes p q) (A B : Finset (Cyclic p q a b)) (e : Bool) where
  u : ℕ
  v : ℕ
  type : ↥A → ↥B → Bool
  l : ↥A → ↥B → Finset (Fin a)
  r : ↥A → ↥B → Finset (Fin b)
  events : Ledger (p^a*q^b) A B e type
  rows : Stops h e u v type l r
  cols : Stops h e u v (fun j i => !(type i j))
    (fun j i => OrderFour.Pure.flip (l i j)) (fun j i => OrderFour.Pure.flip (r i j))

def Schedule.record (s : Schedule h A B e) (sp : Spectral A B) (two : B.card%4=2) :
    Changes.Record h A B e := by
  have even : A.card%4=2 := by rw [sp.2.1];exact two
  let c := s.rows.single sp two
  let d := s.cols.single sp.symm even
  exact ⟨s.u,s.v,s.type,s.events,⟨s.l,s.r,c,d⟩,
    s.cols.last c (fun _ _ => rfl) (fun _ _ => rfl) sp.symm even,
    s.rows.last d (fun _ _ => (OrderFour.Pure.flip_flip _).symm)
      (fun _ _ => (OrderFour.Pure.flip_flip _).symm) sp two⟩

def Schedulable (h : Primes p q) (a b : ℕ) : Prop :=
  ∀ A B : Finset (Cyclic p q a b), Spectral A B → B.card%4=2 → 6 ≤ B.card →
    ∀ e, Nonempty (Schedule h A B e)

theorem Schedulable.exhaust (s : Schedulable h a b) : Exhaustion h a b := by
  intro A B sp two large e
  obtain ⟨t⟩ := s A B sp two large e
  exact ⟨t.record sp two⟩

theorem Schedulable.pair (s : Schedulable h a b) (sp : Spectral A B) (two : B.card%4=2) :
    Conclusion h A B := s.exhaust.pair sp two

theorem Schedulable.common (s : Schedulable h a b) (Y : Finset (Cyclic p q a b))
    (two : Y.card%4=2) : ∀ X, Spectral X Y → Tiles X (canonical h Y) :=
  s.exhaust.common Y two

theorem Schedulable.periodic (s : Schedulable h a b) (two : B.card%4=2)
    {Ω : Set ℝ} (hm : MeasurableSet Ω) (bounded : Bornology.IsBounded Ω)
    (measure : MeasureTheory.volume Ω = 1)
    (orth : OrderFour.Line.Orthogonal Ω (OrderFour.Line.frequencies (1/B.card) B)) :
    OrderFour.Line.Tiling Ω (OrderFour.Line.translates (1/B.card) (canonical h B)) :=
  s.exhaust.periodic two hm bounded measure orth

end OrderFour.History
