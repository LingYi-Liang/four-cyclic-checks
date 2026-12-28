import OrderFour.Harmonic
set_option autoImplicit false
noncomputable section
open MeasureTheory AddCircle Complex Set Filter
open scoped Real ENNReal
namespace OrderFour.Line

variable {Ω : Set ℝ} {t a : ℝ} {K : ℕ}

def slice (Ω : Set ℝ) (t : ℝ) (K : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range K).filter fun n => x+n*t ∈ Ω

/-- A bounded set is contained in K adjacent intervals of length t. -/
theorem window (hΩ : Bornology.IsBounded Ω) (ht : 0 < t) :
    ∃ a : ℝ, ∃ K : ℕ, Ω ⊆ Ioc a (a+K*t) := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hΩ
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*r+1)/t)
  have nt := (div_lt_iff₀ ht).mp hn
  refine ⟨-r-1,n,fun x hx => ?_⟩
  have u := hr hx
  rw [Metric.mem_closedBall, Real.dist_eq,sub_zero,abs_le] at u
  exact ⟨by linarith,by linarith⟩

theorem slice_iff (n : ℕ) (x : ℝ) :
    n ∈ slice Ω t K x ↔ n < K ∧ x+n*t ∈ Ω := by
  classical
  simp [slice]

theorem int_slice (ht : 0 < t) (hΩ : Ω ⊆ Ioc a (a+K*t))
    {x : ℝ} (hx : x ∈ Ioc a (a+t)) (z : ℤ) :
    x+z*t ∈ Ω ↔ ∃ n ∈ slice Ω t K x, (n:ℤ) = z := by
  constructor
  · intro h
    obtain ⟨hl,hr⟩ := hΩ h
    have lo : 0 ≤ z := by
      by_contra! e
      have hz : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      have := hx.2
      nlinarith
    have hi : (z:ℝ) < K := by
      have := hx.1
      nlinarith
    have en : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg lo
    refine ⟨z.toNat,(slice_iff _ _).mpr ⟨?_,by rwa [en]⟩,Int.toNat_of_nonneg lo⟩
    exact_mod_cast en.trans_lt hi
  · rintro ⟨n,hn,rfl⟩
    simpa using ((slice_iff n x).mp hn).2

def periodize (Ω : Set ℝ) (t : ℝ) (K : ℕ) (s x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range K, Ω.indicator (wave s) (x+n*t)

theorem shifted_L2 (hm : MeasurableSet Ω) (s c : ℝ) :
    MemLp (fun x : ℝ => Ω.indicator (wave s) (x+c)) 2
      (volume.restrict (Ioc a (a+t))) := by
  apply MemLp.of_bound _ 1
  · filter_upwards with x
    by_cases h : x+c ∈ Ω
    · simp [h]
    · simp [h]
  · exact (((continuous_wave s).measurable.indicator hm).comp
      (measurable_id.add_const c)).aestronglyMeasurable

theorem periodize_L2 (hm : MeasurableSet Ω) (K : ℕ) (s : ℝ) :
    MemLp (periodize Ω t K s) 2 (volume.restrict (Ioc a (a+t))) :=
  memLp_finsetSum (Finset.range K)
    (f := fun n x => Ω.indicator (wave s) (x+n*t)) fun n _ => shifted_L2 hm s (n*t)

theorem unfold_integral (ht : 0 < t) (hm : MeasurableSet Ω)
    (hΩ : Ω ⊆ Ioc a (a+K*t)) (s : ℝ) :
    (∫ x in a..a+t, periodize Ω t K s x) = ∫ x in Ω, wave s x := by
  let f := Ω.indicator (wave s)
  let v := fun i : ℕ => a + i*t
  have hv (i : ℕ) : v (i+1) = a+t+i*t := by unfold v; push_cast; ring
  have hint (i : ℕ) : IntervalIntegrable f volume (v i) (v (i+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by rw [hv]; unfold v; linarith)]
    exact ((continuous_wave s).integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator hm
  have hh (i : ℕ) (_ : i ∈ Finset.range K) :
      IntervalIntegrable (fun x => f (x+i*t)) volume a (a+t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      ((shifted_L2 hm s _).integrable (by norm_num))
  unfold periodize
  change (∫ x in a..a+t, ∑ i ∈ Finset.range K, f (x+i*t)) = _
  rw [intervalIntegral.integral_finsetSum (f:= fun (i : ℕ) x => f (x+i*t)) hh]
  calc
    _ = ∑ i ∈ Finset.range K, ∫ x in v i..v (i+1), f x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_comp_add_right,hv]
    _ = ∫ x in v 0..v K, f x := intervalIntegral.sum_integral_adjacent_intervals fun i _ => hint i
    _ = ∫ x in Ω, wave s x := by
      rw [show v 0 = a by simp [v], intervalIntegral.integral_of_le
        (show a ≤ v K from le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg K) ht.le))]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x h => Set.indicator_of_notMem (fun hx => h (hΩ hx)) (wave s))]
      exact integral_indicator hm

theorem periodize_coeff (ht : 0 < t) (hm : MeasurableSet Ω)
    (hΩ : Ω ⊆ Ioc a (a+K*t)) (s : ℝ) (k : ℤ) :
    (∫ x in a..a+t, coeff t k x * periodize Ω t K s x) =
      ∫ x in Ω, wave (-(k:ℝ)/t+s) x := by
  rw [← unfold_integral ht hm hΩ]
  have step (x : ℝ) : coeff t k x * periodize Ω t K s x =
      periodize Ω t K (-(k:ℝ)/t+s) x := by
    rw [periodize,Finset.mul_sum,periodize]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : x+n*t ∈ Ω
    · rw [indicator_of_mem h,indicator_of_mem h,add_freq,← coeff_shift ht k n x]
      rfl
    · simp [h]
  simp_rw [step]

end OrderFour.Line
