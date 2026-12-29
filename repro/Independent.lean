import Fuglede.Targets
import Fuglede.LineTarget
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded

/- Read only these definitions, the two frozen specifications and Mathlib
   to interpret the challenge. No theorem from the solution is imported. -/
set_option autoImplicit false
noncomputable section
namespace Independent
open Finset MeasureTheory Filter
open scoped Classical
variable {N : ℕ}

def MatrixPair (X Y : Finset (ZMod N)) : Prop :=
  X.card = Y.card ∧ ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
    ∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) *
      ((y.val : ℂ) - (z.val : ℂ)) / N) = 0

def zeroes (p d : ℕ) (X : Finset (ZMod N)) : Finset (Fin d) :=
  univ.filter fun i => ∑ x ∈ X, Complex.exp
    (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ)^(i.val+1)) = 0

def reflected (p d : ℕ) (X Y : Finset (ZMod N)) : Prop :=
  (zeroes p d Y).card = Y.card.factorization p ∧
  ∀ i : Fin d, i ∈ zeroes p d X ↔ i.rev ∈ zeroes p d Y

def first (p d : ℕ) (X : Finset (ZMod N)) (x y : ZMod N) : Prop :=
  ∃ i ∈ zeroes p d X, x.val % p^i.val = y.val % p^i.val ∧
    x.val / p^i.val % p ≠ y.val / p^i.val % p

def separated (p q a b : ℕ) (X : Finset (ZMod N)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → first 2 2 X x y ∨ first p a X x y ∨ first q b X x y

def fixed (p d : ℕ) (Y : Finset (ZMod N)) (t : ZMod N) : Prop :=
  ∀ i ∈ zeroes p d Y, t.val / p^(d-1-i.val) % p = 0

def complement [NeZero N] (p q a b : ℕ) (Y : Finset (ZMod N)) :=
  univ.filter fun t => fixed 2 2 Y t ∧ fixed p a Y t ∧ fixed q b Y t

def FinitePaper : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q], p.Prime → q.Prime → 2<p → p<q →
    0<a → 0<b → ∀ Y : Finset (ZMod (4*p^a*q^b)), Y.card%4=2 →
    (∃ X, MatrixPair X Y) →
    (∃ u ≤ a, ∃ v ≤ b, Y.card=2*p^u*q^v) ∧ Y.card ∣ 4*p^a*q^b ∧
    separated p q a b Y ∧ ∀ X, MatrixPair X Y →
      reflected 2 2 X Y ∧ reflected p a X Y ∧ reflected q b X Y ∧
      separated p q a b X ∧ Fuglede.Tiles X (complement p q a b Y)

def CommonPaper : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q], p.Prime → q.Prime → 2<p → p<q →
    0<a → 0<b → ∀ Y : Finset (ZMod (4*p^a*q^b)), Y.card%4=2 →
    ∃ T, T = complement p q a b Y ∧ ∀ X, Fuglede.Spectral X Y → Fuglede.Tiles X T

def RealisedPaper : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q], p.Prime → q.Prime → 2<p → p<q →
    0<a → 0<b → ∀ u ≤ a, ∀ v ≤ b, ∃ X Y : Finset (ZMod (4*p^a*q^b)),
    MatrixPair X Y ∧ Y.card=2*p^u*q^v ∧ Y.card%4=2 ∧
      Fuglede.Tiles X (complement p q a b Y)

def grid (N : ℕ) (Γ : Finset ℝ) :=
  ∀ γ ∈ Γ, 0 ≤ γ ∧ γ < 1 ∧ ∃ k : ℤ, γ=(k:ℝ)/N

def residues (N : ℕ) [NeZero N] (Γ : Finset ℝ) :=
  (univ : Finset (ZMod N)).filter fun y => (y.val:ℝ)/N ∈ Γ

def frequencies (Γ : Finset ℝ) : Set ℝ :=
  {s | ∃ γ ∈ Γ, ∃ k : ℤ, s=(Γ.card:ℝ)*(γ+k)}

def orthogonal (Ω : Set ℝ) (Γ : Finset ℝ) :=
  ∀ s ∈ frequencies Γ, ∀ t ∈ frequencies Γ, s≠t →
    (∫ x in Ω, Complex.exp (2 * Real.pi * Complex.I * ((s:ℂ)-t) * x))=0

def translations (m : ℕ) (T : Finset (ZMod N)) : Set ℝ :=
  {z | ∃ n : ℤ, (n : ZMod N) ∈ T ∧ z=(n:ℝ)/m}

def PeriodicPaper : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q], p.Prime → q.Prime → 2<p → p<q →
    0<a → 0<b → ∀ (Ω : Set ℝ) (Γ : Finset ℝ), NullMeasurableSet Ω volume →
    Bornology.IsBounded Ω → volume Ω=1 → grid (4*p^a*q^b) Γ →
    Γ.card%4=2 → orthogonal Ω Γ →
    Fuglede.Line.Tiling Ω (translations Γ.card
      (complement p q a b (residues (4*p^a*q^b) Γ)))

def LineApplication : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q], p.Prime → q.Prime → 2<p → p<q →
    0<a → 0<b → ∀ Y : Finset (ZMod (4*p^a*q^b)), Y.card%4=2 →
    ∀ Ω : Set ℝ, MeasurableSet Ω → Bornology.IsBounded Ω → volume Ω=1 →
    Fuglede.Line.Spectrum Ω {s | ∃ y ∈ Y, ∃ k : ℤ,
      s=((y.val:ℝ)/(4*p^a*q^b:ℕ)+k)/(1/Y.card)} → ∃ T, Fuglede.Line.Tiling Ω T

end Independent
