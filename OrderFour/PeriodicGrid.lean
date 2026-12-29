import OrderFour.SpectralGrid
set_option autoImplicit false
noncomputable section
namespace OrderFour.Statement
open Finset Tiling
open scoped Classical
variable {N p q a b d : ℕ} {X Y : Finset (ZMod N)}

open MeasureTheory Filter
variable {Ω V : Set ℝ} {Γ : Finset ℝ}

/-- Orthogonalities in the real variable, with the given grid
and all its integer translates scaled by the grid cardinality. -/
def orthogonality (Ω : Set ℝ) (Γ : Finset ℝ) :=
  ∀ s ∈ spectrum Γ, ∀ t ∈ spectrum Γ, s≠t →
    (∫ x in Ω, Complex.exp (2 * Real.pi * Complex.I * ((s:ℂ)-t) * x))=0

def translations (m : ℕ) (T : Finset (ZMod N)) : Set ℝ :=
  {z | ∃ n : ℤ, (n : ZMod N) ∈ T ∧ z=(n:ℝ)/m}

theorem real_orth (o : orthogonality Ω Γ) : Line.Orthogonal Ω (spectrum Γ) := by
  intro s hs t ht ne
  have test (x : ℝ) : Line.wave s x * star (Line.wave t x) =
      Complex.exp (2 * Real.pi * Complex.I * ((s:ℂ)-t) * x) := by
    unfold Line.wave
    rw [Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
    congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  simp_rw [test]
  exact o _ hs _ ht ne

theorem all_representatives [NeZero N] (T : Finset (ZMod N)) (m : ℕ) :
    Line.translates (1/(m:ℝ)) T=translations m T := by
  ext z
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact ⟨n,hn,by rw [one_div,div_eq_mul_inv]⟩
  rintro ⟨n,hn,rfl⟩
  exact ⟨n,hn,by rw [one_div,div_eq_mul_inv]⟩

variable [NeZero p] [NeZero q]

/-- Periodic-spectrum consequence, allowing Lebesgue-measurable
sets and only requiring orthogonality of the given frequencies. -/
theorem periodic_grid (hp : p.Prime) (hq : q.Prime) (odd : 2<p) (lt : p<q)
    (hm : NullMeasurableSet Ω volume) (bound : Bornology.IsBounded Ω)
    (mass : volume Ω=1) (grid : onGrid (4*p^a*q^b) Γ)
    (two : Γ.card%4=2) (orth : orthogonality Ω Γ) :
    let Y := residueSet (4*p^a*q^b) Γ
    let T := translations Γ.card (digits p q a b Y)
    T.Countable ∧ ∀ᵐ x ∂volume, ∃! u : ℝ, u ∈ T ∧ x-u ∈ Ω := by
  let h : Primes p q := ⟨hp,hq,odd,lt⟩
  let Y := residueSet (4*p^a*q^b) Γ
  have card : Y.card=Γ.card := grid_card grid
  have residue : Y.card%4=2 := by rw [card,two]
  have o : Line.Orthogonal Ω (Line.frequencies (1/Y.card) Y) := by
    rw [card,grid_spectrum grid]
    exact real_orth orth
  have t := almost_periodic hm bound mass residue o ((Paper.finite h).common _ residue)
  rw [card,all_representatives,← specified_digits h] at t
  exact t

end OrderFour.Statement
