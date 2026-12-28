import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Fourier uniqueness for the periodised inner products on an
arbitrary interval of length t. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory AddCircle Complex Set Filter
open scoped Real ENNReal
namespace OrderFour.Line
def wave (s x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * s * x : ℝ) * Complex.I)

theorem wave_ne (s x : ℝ) : wave s x ≠ 0 := exp_ne_zero _

@[simp] theorem norm_wave (s x : ℝ) : ‖wave s x‖ = 1 := norm_exp_ofReal_mul_I _

@[simp] theorem wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]

theorem continuous_wave (s : ℝ) : Continuous (wave s) := by unfold wave; fun_prop

theorem add_freq (s u x : ℝ) : wave (s+u) x = wave s x * wave u x := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem add_space (s x y : ℝ) : wave s (x+y) = wave s x * wave s y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem inner_wave (s u x : ℝ) : wave s x * star (wave u x) = wave (s-u) x := by
  unfold wave
  rw [← starRingEnd_apply,← Complex.exp_conj,map_mul,Complex.conj_ofReal,conj_I,← Complex.exp_add]
  congr 1; push_cast; ring

def coeff (t : ℝ) (k : ℤ) := wave (-(k:ℝ)/t)

theorem to_fourier (t : ℝ) (k : ℤ) (x : ℝ) :
    fourier (-k) (x : AddCircle t) = coeff t k x := by
  rw [fourier_coe_apply]
  unfold coeff wave
  congr 1; push_cast; ring

theorem coeff_shift {t : ℝ} (ht : 0 < t) (k : ℤ) (n : ℕ) (x : ℝ) :
    coeff t k (x+n*t) = coeff t k x := by
  unfold coeff
  rw [add_space]
  have hc : wave (-(k:ℝ)/t) (n*t) = 1 := by
    unfold wave
    rw [← Complex.exp_int_mul_two_pi_mul_I (-k*n)]
    congr 1; push_cast
    have nz : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    field_simp
  rw [hc,mul_one]

theorem coeff_integral (a : ℝ) {t : ℝ} (ht : 0 < t) (k : ℤ) :
    (∫ x in a..a+t, coeff t k x) = if k=0 then (t:ℂ) else 0 := by
  split
  next e =>
    subst k
    simp [coeff,intervalIntegral.integral_const,Complex.real_smul]
  next ne =>
    have : Fact (0 < t) := ⟨ht⟩
    have h := fourierCoeff_eq_intervalIntegral (⇑(fourier (T:=t) 0)) k a
    rw [fourierCoeff_fourier,Pi.single_eq_of_ne ne] at h
    simp only [fourier_zero,smul_eq_mul,mul_one,to_fourier,Complex.real_smul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (ofReal_ne_zero.mpr (one_div_ne_zero ht.ne'))

theorem uniqueness {f : ℝ → ℂ} {a t : ℝ} (ht : 0 < t)
    (hf : MemLp f 2 (volume.restrict (Ioc a (a+t))))
    (h : ∀ k : ℤ, (∫ x in a..a+t, coeff t k x * f x) = 0) :
    ∀ᵐ x ∂volume.restrict (Ioc a (a+t)), f x = 0 := by
  have lt : a < a+t := by linarith
  have vanish (k : ℤ) : fourierCoeffOn lt f k = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [smul_eq_mul,to_fourier,add_sub_cancel_left,h,smul_zero]
  have hs := tsum_sq_fourierCoeffOn lt hf
  simp only [vanish,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),tsum_zero,
    add_sub_cancel_left,smul_eq_mul,intervalIntegral.integral_of_le lt.le] at hs
  have he := (mul_eq_zero.mp hs.symm).resolve_left (inv_ne_zero ht.ne')
  have hint : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Ioc a (a+t))) :=
    (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).mp he
  filter_upwards [hz] with x hx
  simpa using hx

theorem recover_constant {f : ℝ → ℂ} {a t : ℝ} (ht : 0 < t)
    (hf : MemLp f 2 (volume.restrict (Ioc a (a+t)))) (c : ℂ)
    (h : ∀ k : ℤ, (∫ x in a..a+t, coeff t k x * f x) =
      (if k=0 then (t:ℂ) else 0)*c) :
    ∀ᵐ x ∂volume.restrict (Ioc a (a+t)), f x = c := by
  have hab : a ≤ a+t := by linarith
  have hi : IntervalIntegrable f volume a (a+t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hf.integrable (by norm_num))
  have aux (k : ℤ) : (∫ x in a..a+t, coeff t k x * (f x - c)) = 0 := by
    have cont : Continuous (coeff t k) := continuous_wave _
    have hf' : IntervalIntegrable (fun x => coeff t k x * f x) volume a (a+t) := by
      simp_rw [mul_comm (coeff t k _)]
      exact hi.mul_continuousOn cont.continuousOn
    have hc : IntervalIntegrable (fun x => coeff t k x * c) volume a (a+t) :=
      (cont.mul continuous_const).intervalIntegrable _ _
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hf' hc,
      h,intervalIntegral.integral_mul_const,coeff_integral a ht,sub_self]
  filter_upwards [uniqueness ht (hf.sub (memLp_const c)) aux] with x hx
  exact sub_eq_zero.mp hx

end OrderFour.Line
