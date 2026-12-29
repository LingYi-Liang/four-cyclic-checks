import OrderFour.CompleteDiagram
import OrderFour.Paper

/- Public endpoints of the proof. The geometric input to the
earlier reduction is derived for both signs and all cardinalities. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Paper
open Tiling OrderFour.Pure
variable {p q a b : ℕ} [NeZero p] [NeZero q]

/-- The former open input to the range-based reduction. -/
theorem construction (h : Primes p q) : Remaining h a b :=
  fun _ _ sp two _ _ _ => Process.diagrams h sp two

theorem structured (h : Primes p q) : Construction h a b :=
  fun _ _ sp two _ => assemble sp two (Process.diagrams h sp two)

/-- No size split or supplied program. -/
theorem first_difference (h : Primes p q) : FirstDifference h a b :=
  fun _ _ sp two => recorded sp two (Process.diagrams h sp two)

/-- All parts of the finite theorem, with the spectrum quantified first. -/
theorem finite (h : Primes p q) : FiniteClaim h a b :=
  finite_iff.mpr (first_difference h)

/-- Theorem 1.1 with precisely the positive exponents of the paper. -/
theorem full (p q a b : ℕ) [NeZero p] [NeZero q] (h : Primes p q)
    (_ha : 0<a) (_hb : 0<b) : FiniteClaim h a b := finite h

theorem fixed_spectrum (h : Primes p q) (Y : Finset (Cyclic p q a b)) (two : Y.card%4=2) :
    ∃ T, T=canonical h Y ∧ ∀ X, Spectral X Y → Tiles X T :=
  ⟨canonical h Y,rfl,(finite h).common Y two⟩

/-- In the paper the positions used by X can also be described in
terms of X itself. This is the first-difference assertion in that form. -/
def SelfSeparated (h : Primes p q) (X : Finset (Cyclic p q a b)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → separates (h.coords a b)
    (positions 2 2 X) (positions p a X) (positions q b X) x y

theorem own_digits (h : Primes p q) {X Y : Finset (Cyclic p q a b)}
    (sp : Spectral X Y) (two : Y.card%4=2) : SelfSeparated h X ∧ SelfSeparated h Y := by
  obtain ⟨_,_,_,_,_,l,r,s,hx,hy,_⟩ := finite h Y two X sp
  constructor
  · unfold SelfSeparated
    rw [l,r,s]
    exact hx
  unfold Hits at hy
  rw [l,r,s,OrderFour.Pure.flip_flip,OrderFour.Pure.flip_flip,OrderFour.Pure.flip_flip] at hy
  exact hy

/-- The real-line consequence with the specified periodic frequencies. -/
theorem periodic (h : Primes p q) : PeriodicClaim h a b := (finite h).periodic

theorem complete (h : Primes p q) :
    FiniteClaim h a b ∧ PeriodicClaim h a b := ⟨finite h,periodic h⟩

end OrderFour.Paper
