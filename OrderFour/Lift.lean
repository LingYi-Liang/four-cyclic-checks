import OrderFour.Periodic
import OrderFour.Endpoint
set_option autoImplicit false
noncomputable section
open MeasureTheory AddCircle Complex Set Filter
open scoped Real ENNReal
namespace OrderFour.Line

variable {Ω : Set ℝ} {t a : ℝ} {K N : ℕ} [NeZero N]
variable {B T : Finset (ZMod N)}

/-- All integer representatives of T scaled by the step t. -/
def translates (t : ℝ) (T : Finset (ZMod N)) : Set ℝ :=
  (fun n : ℤ => (n:ℝ)*t) '' {n | (n : ZMod N) ∈ T}

def Tiling (Ω U : Set ℝ) : Prop :=
  U.Countable ∧ ∀ᵐ x ∂volume, ∃! u : ℝ, u ∈ U ∧ x - u ∈ Ω

theorem integers {S : Finset ℕ}
    (inj : Set.InjOn (fun n : ℕ => (n : ZMod N)) S)
    (tile : Tiles (S.image (fun n : ℕ => (n:ZMod N))) T) (z : ℤ) :
    ∃! u : ℤ, (u : ZMod N) ∈ T ∧ ∃ n ∈ S, (n:ℤ) = z-u := by
  obtain ⟨⟨⟨s,hs⟩,⟨v,hv⟩⟩,eq,uniq⟩ := tile z
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hs
  change (n:ZMod N)+v = z at eq
  refine ⟨z-n,⟨?_,n,hn,by omega⟩,?_⟩
  · show ((z-n:ℤ) : ZMod N) ∈ T
    rw [Int.cast_sub,Int.cast_natCast,← eq,add_sub_cancel_left]
    exact hv
  · rintro u ⟨hu,r,hr,he⟩
    have e : (r:ZMod N) + u = z := by
      have := congrArg (fun i : ℤ => (i : ZMod N)) he
      have e' : (r:ZMod N) = (z:ZMod N)-(u:ZMod N) := by simpa using this
      exact eq_sub_iff_add_eq.mp e'
    have hvv := uniq (⟨(r:ZMod N),Finset.mem_image_of_mem _ hr⟩,⟨(u:ZMod N),hu⟩) e
    have er : r = n := inj hr hn (congrArg (fun x => x.1.val) hvv)
    omega

theorem lift_at (ht : 0 < t) (hΩ : Ω ⊆ Ioc a (a+K*t)) (hb : B.Nonempty)
    (tile : ∀ A, Spectral A B → Tiles A T)
    {x : ℝ} (hx : x ∈ Ioc a (a+t)) (hg : gram (slice Ω t K x) B) (z : ℤ) :
    ∃! v : ℝ, v ∈ translates t T ∧ x+z*t-v ∈ Ω := by
  obtain ⟨u,⟨hu,he⟩,uniq⟩ := integers (hg.injective hb) (tile _ (hg.spectral hb)) z
  have e (i : ℤ) : x+z*t-i*t = x+((z-i:ℤ):ℝ)*t := by push_cast; ring
  refine ⟨(u:ℝ)*t,⟨⟨u,hu,rfl⟩,?_⟩,?_⟩
  · rw [e]
    exact (int_slice ht hΩ hx _).mpr he
  · rintro _ ⟨⟨i,hi,rfl⟩,hj⟩
    rw [e] at hj
    rw [uniq i ⟨hi,(int_slice ht hΩ hx _).mp hj⟩]

/-- The entire analytic implication for an arbitrary period and
denominator, taking a finite common complement as input. Completeness
of the real exponentials is not needed. -/
theorem of_common (hm : MeasurableSet Ω) (bound : Bornology.IsBounded Ω)
    (mu : volume Ω = 1) (ht : 0 < t) (size : t*B.card=1)
    (orth : Orthogonal Ω (frequencies t B))
    (tile : ∀ A, Spectral A B → Tiles A T) :
    Tiling Ω (translates t T) := by
  refine ⟨(Set.to_countable _).image _,?_⟩
  obtain ⟨a,K,hΩ⟩ := window bound ht
  have hb : B.Nonempty := by
    by_contra bad
    simp [Finset.not_nonempty_iff_eq_empty.mp bad] at size
  have good := (ae_restrict_iff' measurableSet_Ioc).mp (fibres hm mu ht size hΩ orth)
  have all : ∀ᵐ w : ℝ ∂volume, ∀ z : ℤ,
      w-z*t ∈ Ioc a (a+t) → gram (slice Ω t K (w-z*t)) B :=
    ae_all_iff.mpr fun z =>
      (measurePreserving_sub_right volume ((z:ℝ)*t)).quasiMeasurePreserving.ae good
  filter_upwards [all] with w hw
  obtain ⟨z,hz,_⟩ := existsUnique_sub_zsmul_mem_Ioc ht w a
  rw [zsmul_eq_mul] at hz
  have result := lift_at ht hΩ hb tile hz (hw z hz) z
  rwa [sub_add_cancel] at result

theorem periodic {p q a b : ℕ} [NeZero p] [NeZero q] {h : Primes p q}
    (fd : FirstDifference h a b) {Y : Finset (OrderFour.Tiling.Cyclic p q a b)}
    (two : Y.card % 4 = 2) (hm : MeasurableSet Ω) (bound : Bornology.IsBounded Ω)
    (mu : volume Ω = 1) (orth : Orthogonal Ω (frequencies (1/Y.card) Y)) :
    Tiling Ω (translates (1/Y.card) (canonical h Y)) := by
  have hp : (0:ℝ) < Y.card := by exact_mod_cast (show 0 < Y.card by omega)
  exact of_common hm bound mu (by positivity) (one_div_mul_cancel hp.ne') orth
    fun A sp => (fd A Y sp two).tiles sp

end OrderFour.Line
