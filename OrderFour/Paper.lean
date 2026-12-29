import OrderFour.Diagram
import OrderFour.Dense

set_option autoImplicit false
noncomputable section
namespace OrderFour.Paper
open Finset Tiling Selections History Changes
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}

/-- No construction hypothesis is present in the proposition. -/
def FiniteClaim (h : Primes p q) (a b : ℕ) : Prop :=
  ∀ Y : Finset (Cyclic p q a b), Y.card%4=2 →
    ∀ X, Spectral X Y → Conclusion h X Y

def PeriodicClaim (h : Primes p q) (a b : ℕ) : Prop :=
  ∀ Y : Finset (Cyclic p q a b), Y.card%4=2 →
    ∀ Ω : Set ℝ, MeasurableSet Ω → Bornology.IsBounded Ω → MeasureTheory.volume Ω=1 →
      OrderFour.Line.Orthogonal Ω (OrderFour.Line.frequencies (1/Y.card) Y) →
      OrderFour.Line.Tiling Ω (OrderFour.Line.translates (1/Y.card) (canonical h Y))

theorem FiniteClaim.common (c : FiniteClaim h a b) (Y : Finset (Cyclic p q a b))
    (two : Y.card%4=2) : ∀ X, Spectral X Y → Tiles X (canonical h Y) := by
  intro X sp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,tile⟩ := c Y two X sp
  exact tile

theorem FiniteClaim.periodic (c : FiniteClaim h a b) : PeriodicClaim h a b := by
  intro Y two Ω hm bound mu orth
  have hp : (0:ℝ) < Y.card := by exact_mod_cast (show 0 < Y.card by omega)
  exact OrderFour.Line.of_common hm bound mu (by positivity) (one_div_mul_cancel hp.ne') orth
    (c.common Y two)

theorem finite_iff : FiniteClaim h a b ↔ FirstDifference h a b := by
  constructor
  · intro c A B sp two
    obtain ⟨_,_,_,_,_,_,_,_,hit,_⟩ := c B two A sp
    exact hit
  · exact fun fd _ two _ sp => fd.result sp two

omit [NeZero p] [NeZero q] in
/-- The equality case in the packing bound is incompatible with the residue of m. -/
theorem strict (h : Primes p q) (two : B.card%4=2) :
    B.card*p ≠ 4*p^a*q^b := by
  intro eq
  have dv : 4 ∣ B.card*p := by rw [eq];exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  have d := (h.cp.pow_left 2).dvd_of_dvd_mul_right dv
  change 4 ∣ B.card at d
  omega

def Outside (p q a b m : ℕ) := m < 2*q ∨ 4*p^a*q^b ≤ m*p

theorem outer (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (sp : Spectral A B) (two : B.card%4=2) (out : Outside p q a b B.card) :
    Conclusion h A B := by
  rcases out with lo|hi
  · exact Small.below_twice h ha hb sp two lo
  · exact Dense.pair h sp two (lt_of_le_of_ne hi (Ne.symm (strict h two)))

theorem outer_common (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (two : B.card%4=2) (out : Outside p q a b B.card) :
    ∀ X, Spectral X B → Tiles X (canonical h B) := by
  intro X sp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,tile⟩ := outer h ha hb sp two out
  exact tile

theorem outer_periodic (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (two : B.card%4=2) (out : Outside p q a b B.card)
    {Ω : Set ℝ} (hm : MeasurableSet Ω) (bound : Bornology.IsBounded Ω)
    (mu : MeasureTheory.volume Ω = 1)
    (orth : OrderFour.Line.Orthogonal Ω (OrderFour.Line.frequencies (1/B.card) B)) :
    OrderFour.Line.Tiling Ω (OrderFour.Line.translates (1/B.card) (canonical h B)) := by
  have hp : (0:ℝ) < B.card := by exact_mod_cast (show 0 < B.card by omega)
  exact OrderFour.Line.of_common hm bound mu (by positivity) (one_div_mul_cancel hp.ne')
    orth (outer_common h ha hb two out)

theorem assemble (sp : Spectral A B) (two : B.card%4=2)
    (make : ∀ e, Nonempty (Diagram h A B e)) : Nonempty (Process h A B) := by
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  have eq := Nat.mul_assoc 4 (p^a) (q^b)
  have one (e : Bool) : ∃ t : OneSign h A B e,
      Last t.data.rows t.data.cols ∧ Last t.data.cols t.data.rows := by
    obtain ⟨raw⟩ := make e
    obtain ⟨s⟩ := raw.schedule sp two
    let w := s.record sp two
    exact ⟨⟨w.u,w.v,w.type,w.system,w.events.highCover sp eq odd two,
      w.events.lowCover sp eq odd two⟩,w.rowEnd,w.colEnd⟩
  obtain ⟨t,lr,rl⟩ := one false
  obtain ⟨u,_⟩ := one true
  obtain ⟨f⟩ := t.combine sp two u lr rl
  exact f.process sp

theorem recorded (sp : Spectral A B) (two : B.card%4=2)
    (make : ∀ e, Nonempty (Diagram h A B e)) : Hits h A B := by
  obtain ⟨w⟩ := assemble sp two make
  exact w.hits sp

/-- The input of the earlier range-based argument. It is now proved
by Paper.construction in MainTheorem. -/
def Remaining (h : Primes p q) (a b : ℕ) : Prop :=
  ∀ A B : Finset (Cyclic p q a b), Spectral A B → B.card%4=2 →
    2*q ≤ B.card → B.card*p < 4*p^a*q^b →
    (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ Small.Cycle q B (x-y)) →
    ∀ e, Nonempty (Diagram h A B e)

theorem conditional (ha : 0<a) (hb : 0<b) (make : Remaining h a b) :
    FiniteClaim h a b ∧ PeriodicClaim h a b := by
  suffices fd : FirstDifference h a b from
    ⟨finite_iff.mpr fd,(finite_iff.mpr fd).periodic⟩
  intro A B sp two
  by_cases out : Outside p q a b B.card
  · obtain ⟨_,_,_,_,_,_,_,_,hit,_⟩ := outer h ha hb sp two out
    exact hit
  by_cases free : Small.Free A B
  · exact free.hits h ha hb sp two
  unfold Small.Free at free
  push Not at free
  unfold Outside at out
  exact recorded sp two (make A B sp two (by omega) (by omega) free)

end OrderFour.Paper
