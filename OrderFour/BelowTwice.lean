import OrderFour.NoGap
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}


/-- The small-cardinality conclusion uses no existence hypothesis
about a partition, a schedule, an ordering or a covering system. -/
theorem below_twice (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (sp : Spectral A B) (two : B.card%4=2) (small : B.card < 2*q) : Conclusion h A B := by
  by_cases lo : B.card < p+q
  · exact below_sum h ha hb sp two lo
  by_cases dv : p ∣ B.card
  · exact divisible h ha hb sp two small dv
  exact (Gap.impossible (A:=A) (B:=B) ⟨h,ha,hb,sp,two,le_of_not_gt lo,small,dv⟩).elim

theorem below_twice_common (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (two : B.card%4=2) (small : B.card < 2*q) :
    ∀ X, Spectral X B → Tiles X (canonical h B) := by
  intro X sp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,tiling⟩ := below_twice h ha hb sp two small
  exact tiling

theorem below_twice_periodic (h : Primes p q) (ha : 0<a) (hb : 0<b) (two : B.card%4=2)
    (small : B.card < 2*q) {Ω : Set ℝ} (hm : MeasurableSet Ω) (bound : Bornology.IsBounded Ω)
    (mu : MeasureTheory.volume Ω = 1)
    (orth : OrderFour.Line.Orthogonal Ω (OrderFour.Line.frequencies (1/B.card) B)) :
    OrderFour.Line.Tiling Ω (OrderFour.Line.translates (1/B.card) (canonical h B)) := by
  have hp : (0:ℝ) < B.card := by exact_mod_cast (show 0 < B.card by omega)
  exact OrderFour.Line.of_common hm bound mu (by positivity) (one_div_mul_cancel hp.ne') orth
    (below_twice_common h ha hb two small)

end OrderFour.Small
