import OrderFour.Edge
import OrderFour.Lift

/- The structured reduction discharges the cardinality formula,
the restored binary first-difference test, synchronisation, the
canonical finite theorem and its almost-everywhere consequence. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour
open Tiling OrderFour.Pure OrderFour.Uniform Filtering

variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}

/-- Data requested of the partition construction. -/
structure Process (h : Primes p q) (A B : Finset (Cyclic p q a b)) where
  u : ℕ
  v : ℕ
  polar : ↥A → ↥B → Bool
  l : ↥A → ↥B → Finset (Fin a)
  r : ↥A → ↥B → Finset (Fin b)
  cuts : Cuts ↥A ↥B
  back : Cuts ↥B ↥A
  forward : Atoms.Model p q u v cuts
  reverse : Atoms.Model p q u v back
  localRow : forward.present polar (fun x => decide (lowBit x.val = 1))
  localCol : reverse.present (fun y x => !(polar x y)) (fun y => decide (lowBit y.val = 1))
  leftCount : ∀ x y, (l x y).card = u
  rightCount : ∀ x y, (r x y).card = v
  row : ∀ (y : ↥B) (x z : ↥A), x ≠ z → Passes h A B x.val z.val y.val
    (polar x y) (l x y) (r x y)
  col : ∀ (x : ↥A) (y w : ↥B), y ≠ w → Passes h B A y.val w.val x.val
    (!(polar x y)) (flip (l x y)) (flip (r x y))
  readRow : ∀ t, (∀ x y, polar x y = t) → ∀ x y w,
    Compared p q u v (l x y) (l x w) (r x y) (r x w)
  readCol : ∀ t, (∀ x y, polar x y = t) → ∀ x z y,
    Compared p q u v (flip (l x y)) (flip (l z y)) (flip (r x y)) (flip (r z y))


theorem flip_binary (t : Bool) : flip (binary t) = binary (!t) := by
  cases t <;> decide

theorem Process.card (r : Process h A B) (sp : Spectral A B) :
    B.card = 2 * p^r.u * q^r.v := by
  obtain ⟨x,hx⟩ := sp.1
  obtain ⟨y,hy⟩ := sp.symm.1
  simpa only [Fintype.card_coe] using r.reverse.population ⟨y,hy⟩ ⟨x,hx⟩

def Process.mark (r : Process h A B) (sp : Spectral A B) : Marked h A B where
  u := r.u
  v := r.v
  polar := r.polar
  l := r.l
  r := r.r
  cuts := r.cuts
  back := r.back
  forward := r.forward
  reverse := r.reverse
  localRow := r.localRow
  localCol := r.localCol
  leftCount := r.leftCount
  rightCount := r.rightCount
  size := r.card sp
  row := fun y x z ne => (r.row y x z ne).separates sp x.property z.property
    (fun eq => ne (Subtype.ext eq))
  col := by
    intro x y w ne
    rw [flip_binary]
    exact (r.col x y w ne).separates sp.symm y.property w.property (fun eq => ne (Subtype.ext eq))
  readRow := r.readRow
  readCol := r.readCol

theorem Process.hits (r : Process h A B) (sp : Spectral A B) : Hits h A B :=
  (r.mark sp).hits sp.1 sp.symm.1

/-- This existence assertion is an explicit remaining obligation. -/
def Construction (h : Primes p q) (a b : ℕ) : Prop :=
  ∀ A B : Finset (Cyclic p q a b), Spectral A B → B.card%4=2 → 6 ≤ B.card →
    Nonempty (Process h A B)

theorem Construction.first (make : Construction h a b) : FirstDifference h a b := by
  intro A B sp two
  by_cases small : B.card=2
  · exact size_two_hit h sp small
  obtain ⟨c⟩ := make A B sp two (by omega)
  exact c.hits sp

theorem Construction.finite (make : Construction h a b) (sp : Spectral A B)
    (two : B.card%4=2) : Conclusion h A B := make.first.result sp two

theorem Construction.real (make : Construction h a b) (two : B.card%4=2)
    {Ω : Set ℝ} (hm : MeasurableSet Ω) (bounded : Bornology.IsBounded Ω)
    (measure : MeasureTheory.volume Ω = 1)
    (orth : OrderFour.Line.Orthogonal Ω (OrderFour.Line.frequencies (1/B.card) B)) :
    OrderFour.Line.Tiling Ω (OrderFour.Line.translates (1/B.card) (canonical h B)) :=
  OrderFour.Line.periodic make.first two hm bounded measure orth

end OrderFour
