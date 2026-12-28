import OrderFour.Window
import OrderFour.Fibre
set_option autoImplicit false
noncomputable section
open MeasureTheory AddCircle Complex Set Filter
open scoped Real ENNReal
namespace OrderFour.Line

variable {Ω : Set ℝ} {t a : ℝ} {K N : ℕ} [NeZero N] {B : Finset (ZMod N)}

/-- Frequencies (y/N + k)/t, with the canonical representatives of y. -/
def freq (t : ℝ) (y : ZMod N) (k : ℤ) := ((y.val:ℝ)/N+k)/t

def frequencies (t : ℝ) (B : Finset (ZMod N)) : Set ℝ :=
  {s | ∃ y ∈ B, ∃ k : ℤ, s = freq t y k}

def Orthogonal (Ω Λ : Set ℝ) : Prop :=
  ∀ s ∈ Λ, ∀ u ∈ Λ, s ≠ u → (∫ x in Ω, wave s x * star (wave u x)) = 0

theorem freq_inj (ht : 0 < t) {y z : ZMod N} {k : ℤ} (e : freq t y k = freq t z 0) :
    y=z ∧ k=0 := by
  have np : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  unfold freq at e
  rw [div_left_inj' ht.ne',Int.cast_zero,add_zero] at e
  field_simp at e
  have f : (y.val:ℤ)+k*(N:ℤ)=z.val := by
    have g : (y.val:ℝ)+k*(N:ℝ)=z.val := by linarith
    exact_mod_cast g
  have eq : y = z := by
    have v := congrArg (fun n : ℤ => (n:ZMod N)) f
    simpa using v
  subst z
  exact ⟨rfl, (mul_eq_zero.mp (add_left_cancel (f.trans (add_zero _).symm))).resolve_right
    (Int.natCast_ne_zero.mpr (NeZero.ne N))⟩

theorem char_wave (ht : 0 < t) (y z : ZMod N) (n : ℕ) :
    wave (freq t y 0 - freq t z 0) (n*t) =
      ZMod.stdAddChar ((n:ZMod N) * (y-z)) := by
  have eq : (n:ZMod N)*(y-z) = ((n:ℤ)*((y.val:ℤ)-(z.val:ℤ)) : ℤ) := by simp
  rw [eq,ZMod.stdAddChar_coe]
  unfold wave freq
  congr 1
  push_cast
  have nz : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have nn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp
  ring

theorem offset (ht : 0 < t) (y z : ZMod N) (K : ℕ) (x : ℝ) :
    periodize Ω t K (freq t y 0 - freq t z 0) x =
      wave (freq t y 0 - freq t z 0) x *
        ∑ n ∈ slice Ω t K x, ZMod.stdAddChar ((n:ZMod N) * (y-z)) := by
  classical
  rw [periodize,slice,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : x+n*t ∈ Ω
  · rw [indicator_of_mem hn,if_pos hn,add_space,char_wave ht]
  · rw [indicator_of_notMem hn,if_neg hn,mul_zero]

theorem moments (hm : MeasurableSet Ω) (mu : volume Ω = 1) (ht : 0 < t)
    (size : t * B.card = 1) (hΩ : Ω ⊆ Ioc a (a+K*t))
    (orth : Orthogonal Ω (frequencies t B)) (y : ZMod N) (hy : y ∈ B)
    (z : ZMod N) (hz : z ∈ B) (k : ℤ) :
    (∫ x in a..a+t, coeff t k x * periodize Ω t K (freq t y 0 - freq t z 0) x) =
       (if k=0 then (t:ℂ) else 0) * (if y=z then (B.card:ℂ) else 0) := by
  rw [periodize_coeff ht hm hΩ, show -(k:ℝ)/t + (freq t y 0 - freq t z 0) =
    freq t y (-k) - freq t z 0 by unfold freq; push_cast; ring]
  by_cases e : freq t y (-k) = freq t z 0
  · obtain ⟨rfl,he⟩ := freq_inj ht e
    have ek : k = 0 := by omega
    have hc : (t:ℂ)*B.card = 1 := by exact_mod_cast congrArg Complex.ofReal size
    rw [e,sub_self,if_pos ek,if_pos rfl,hc]
    simp [measureReal_def,mu]
  · have he := orth _ ⟨y,hy,-k,rfl⟩ _ ⟨z,hz,0,rfl⟩ e
    simp_rw [inner_wave] at he
    rw [he]
    split
    next h =>
      rw [if_neg (show y ≠ z from fun hyz => e (by simp [hyz,h])),mul_zero]
    next => rw [zero_mul]

theorem fibres (hm : MeasurableSet Ω) (mu : volume Ω = 1) (ht : 0 < t)
    (size : t * B.card = 1) (hΩ : Ω ⊆ Ioc a (a+K*t))
    (orth : Orthogonal Ω (frequencies t B)) :
    ∀ᵐ x ∂volume.restrict (Ioc a (a+t)), gram (slice Ω t K x) B := by
  unfold gram
  refine ae_all_iff.mpr fun y => ae_all_iff.mpr fun hy =>
    ae_all_iff.mpr fun z => ae_all_iff.mpr fun hz => ?_
  have ev := recover_constant ht (periodize_L2 hm K (freq t y 0 - freq t z 0))
    _ (moments hm mu ht size hΩ orth y hy z hz)
  filter_upwards [ev] with x hx
  rw [offset ht] at hx
  by_cases eq : y=z
  · simpa only [eq,sub_self,wave_zero,one_mul] using hx
  · rw [if_neg eq] at hx ⊢
    exact (mul_eq_zero.mp hx).resolve_left (wave_ne _ _)

end OrderFour.Line
