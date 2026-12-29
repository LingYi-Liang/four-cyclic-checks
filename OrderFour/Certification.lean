import OrderFour.CoverFromChanges
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
open Selections Tiling
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {h : Primes p q} {A B : Finset (Cyclic p q a b)}

/-- The raw single-sign data. Every change records the original
labels and the rank-one rectangles at that operation. The sign
decomposition and the projection identities are proved separately. -/
structure Record (h : Primes p q) (A B : Finset (Cyclic p q a b)) (e : Bool) where
  u : ℕ
  v : ℕ
  type : ↥A → ↥B → Bool
  events : Ledger (p^a*q^b) A B e type
  system : Oriented h e u v A B type
  rowEnd : Last system.rows system.cols
  colEnd : Last system.cols system.rows

def Exhaustion (h : Primes p q) (a b : ℕ) : Prop :=
  ∀ A B : Finset (Cyclic p q a b), Spectral A B → B.card%4=2 → 6 ≤ B.card →
    ∀ e, Nonempty (Record h A B e)

theorem Exhaustion.systems (all : Exhaustion h a b) : OneSignConstruction h a b := by
  intro X Y sp two large e
  obtain ⟨w⟩ := all X Y sp two large e
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  have eq := Nat.mul_assoc 4 (p^a) (q^b)
  exact ⟨⟨w.u,w.v,w.type,w.system,w.events.highCover sp eq odd two,
    w.events.lowCover sp eq odd two⟩,w.rowEnd,w.colEnd⟩

theorem Exhaustion.pair (all : Exhaustion h a b) (sp : Spectral A B)
    (two : B.card%4=2) : Conclusion h A B := all.systems.filters.finite sp two

theorem Exhaustion.common (all : Exhaustion h a b) (Y : Finset (Cyclic p q a b))
    (two : Y.card%4=2) : ∀ X, Spectral X Y → Tiles X (canonical h Y) :=
  fun X sp => (all.systems.filters.produce.first X Y sp two).tiles sp

theorem Exhaustion.periodic (all : Exhaustion h a b) (two : B.card%4=2)
    {Ω : Set ℝ} (hm : MeasurableSet Ω) (bounded : Bornology.IsBounded Ω)
    (measure : MeasureTheory.volume Ω = 1)
    (orth : OrderFour.Line.Orthogonal Ω (OrderFour.Line.frequencies (1/B.card) B)) :
    OrderFour.Line.Tiling Ω (OrderFour.Line.translates (1/B.card) (canonical h B)) :=
  all.systems.filters.real two hm bounded measure orth

end OrderFour.Changes
