import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
open MeasureTheory
namespace Fuglede.Line

noncomputable def wave (s x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * s * x : ℝ) * Complex.I)

def Spectrum (Ω Λ : Set ℝ) : Prop :=
  Λ.Countable ∧
  (∀ s ∈ Λ, ∀ t ∈ Λ, s ≠ t →
    ∫ x in Ω, wave s x * star (wave t x) ∂volume = 0) ∧
  ∀ f : ℝ → ℂ, MemLp f 2 (volume.restrict Ω) →
    (∀ t ∈ Λ, ∫ x in Ω, f x * star (wave t x) ∂volume = 0) →
    ∀ᵐ x ∂(volume.restrict Ω), f x = 0

def Tiling (Ω T : Set ℝ) : Prop :=
  T.Countable ∧ ∀ᵐ x ∂volume, ∃! t : ℝ, t ∈ T ∧ x - t ∈ Ω

end Fuglede.Line
