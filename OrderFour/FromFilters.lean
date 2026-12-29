import OrderFour.Reverse

set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling Filtering
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {A B : Finset (Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}
variable (s : Sheet h u v A B f l r)

/-- All local stopping data are consequences of the two filter
families, their initial paths and the last-split depth comparison. -/
theorem Sheet.makeStops (sp : Spectral A B)
    {f' : ↥B → ↥A → Bool} {l' : ↥B → ↥A → Finset (Fin a)} {r' : ↥B → ↥A → Finset (Fin b)}
    (t : Sheet h u v B A f' l' r') (meet : Overlap s t)
    (ls : l' = (fun j x => OrderFour.Pure.flip (l x j)))
    (rs : r' = (fun j x => OrderFour.Pure.flip (r x j))) :
    ∃ cuts, ∃ m : Model p q u v cuts, m.present f (fun x => bit x.val) := by
  subst l' r'
  let α := fun x : ↥A => seq (h.coords a b x.val).1.2
  let β := fun x : ↥A => seq (h.coords a b x.val).2
  let L := fun j x => (l x j).image Fin.val
  let R := fun j x => (r x j).image Fin.val
  exact from_openings (L:=L) (R:=R) (α:=α) (β:=β) h
    (fun j => Classical.choice (s.open_all sp t meet j))

structure Filters (h : Primes p q) (A B : Finset (Cyclic p q a b)) where
  u : ℕ
  v : ℕ
  polar : ↥A → ↥B → Bool
  left : ↥A → ↥B → Finset (Fin a)
  right : ↥A → ↥B → Finset (Fin b)
  rows : Sheet h u v A B polar left right
  cols : Sheet h u v B A (fun j x => !(polar x j))
    (fun j x => OrderFour.Pure.flip (left x j)) (fun j x => OrderFour.Pure.flip (right x j))
  rowDepths : Overlap rows cols
  colDepths : Overlap cols rows

theorem Filters.process (w : Filters h A B) (sp : Spectral A B) :
    Nonempty (Process h A B) := by
  obtain ⟨P,p,hp⟩ := w.rows.makeStops sp w.cols w.rowDepths rfl rfl
  obtain ⟨Q,q,hq⟩ := w.cols.makeStops sp.symm w.rows w.colDepths
    (by funext i j;exact (OrderFour.Pure.flip_flip _).symm)
    (by funext i j;exact (OrderFour.Pure.flip_flip _).symm)
  exact ⟨⟨w.u,w.v,w.polar,w.left,w.right,P,Q,p,q,hp,hq,
    w.rows.cl,w.rows.cr,w.rows.pass,w.cols.pass⟩⟩

def FilterConstruction (h : Primes p q) (a b : ℕ) : Prop :=
  ∀ A B : Finset (Cyclic p q a b), Spectral A B → B.card % 4 = 2 → 6 ≤ B.card →
    Nonempty (Filters h A B)

theorem FilterConstruction.produce (w : FilterConstruction h a b) : Construction h a b := by
  intro A B sp two size
  obtain ⟨s⟩ := w A B sp two size
  exact s.process sp

theorem FilterConstruction.finite (w : FilterConstruction h a b)
    (sp : Spectral A B) (two : B.card % 4 = 2) : Conclusion h A B :=
  w.produce.finite sp two

theorem FilterConstruction.real (w : FilterConstruction h a b) (two : B.card%4=2)
    {Ω : Set ℝ} (hm : MeasurableSet Ω) (bounded : Bornology.IsBounded Ω)
    (measure : MeasureTheory.volume Ω = 1)
    (orth : OrderFour.Line.Orthogonal Ω (OrderFour.Line.frequencies (1/B.card) B)) :
    OrderFour.Line.Tiling Ω (OrderFour.Line.translates (1/B.card) (canonical h B)) :=
  w.produce.real two hm bounded measure orth

end OrderFour.Selections
