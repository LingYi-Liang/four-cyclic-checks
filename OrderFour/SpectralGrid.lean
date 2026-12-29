import OrderFour.TheoremOne
set_option autoImplicit false
noncomputable section
namespace OrderFour.Statement
open Finset Tiling
open scoped Classical
variable {N p q a b d : ℕ} {X Y : Finset (ZMod N)}

open MeasureTheory Filter
variable {Ω V : Set ℝ} {Γ : Finset ℝ}

theorem tiling_ae {T : Set ℝ} (e : V =ᵐ[volume] Ω) (h : Line.Tiling V T) :
    Line.Tiling Ω T := by
  have all : ∀ᵐ x ∂volume, ∀ t ∈ T, (x-t ∈ V ↔ x-t ∈ Ω) := by
    apply (ae_ball_iff h.1).mpr
    intro t _
    have points : ∀ᵐ y ∂volume, y ∈ V ↔ y ∈ Ω := e.mono fun _ ex => iff_of_eq ex
    exact (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae points
  refine ⟨h.1,?_⟩
  filter_upwards [all,h.2] with x hx cover
  obtain ⟨t,⟨ht,k⟩,unique⟩ := cover
  exact ⟨t,⟨ht,(hx t ht).mp k⟩,fun u m => unique _ ⟨m.1,(hx u m.1).mpr m.2⟩⟩

variable [NeZero N]

theorem almost_periodic {T : Finset (ZMod N)} (hm : NullMeasurableSet Ω volume)
    (bound : Bornology.IsBounded Ω) (mass : volume Ω=1)
    (two : Y.card%4=2)
    (orth : Line.Orthogonal Ω (Line.frequencies (1/Y.card) Y))
    (common : ∀ X, Spectral X Y → Tiles X T) : Line.Tiling Ω (Line.translates (1/Y.card) T) := by
  obtain ⟨V,sub,hv,e⟩ := hm.exists_measurable_subset_ae_eq
  have pos : 0<(Y.card:ℝ) := by exact_mod_cast (show 0<Y.card by omega)
  apply tiling_ae e
  apply Line.of_common hv (bound.subset sub) ((measure_congr e).trans mass)
    (by positivity) (one_div_mul_cancel pos.ne') _ common
  intro s m t n ne
  rw [setIntegral_congr_set e]
  exact orth _ m _ n ne

def onGrid (N : ℕ) (Γ : Finset ℝ) :=
  ∀ γ ∈ Γ, 0≤γ ∧ γ<1 ∧ ∃ k : ℤ, γ=(k:ℝ)/N

def residueSet (N : ℕ) [NeZero N] (Γ : Finset ℝ) :=
  (univ : Finset (ZMod N)).filter fun y => (y.val:ℝ)/N ∈ Γ

theorem grid_image (g : onGrid N Γ) :
    (residueSet N Γ).image (fun y => (y.val:ℝ)/N)=Γ := by
  have pos : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  ext γ
  rw [mem_image]
  constructor
  · rintro ⟨y,m,rfl⟩
    exact (mem_filter.mp m).2
  intro m
  obtain ⟨a,b,k,e⟩ := g _ m
  rw [e] at a b
  have u : (0:ℝ)≤k := by simpa using (le_div_iff₀ pos).mp a
  have v : (k:ℝ)<N := by simpa using (div_lt_iff₀ pos).mp b
  have k0 : 0≤k := by exact_mod_cast u
  have kN : k<(N:ℤ) := by exact_mod_cast v
  let y : ZMod N := k.toNat
  have val : y.val=k.toNat := ZMod.val_natCast_of_lt (by omega)
  have key : (y.val:ℝ)/N=γ := by
    rw [val,e]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg k0
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,by rw [key];exact m⟩,key⟩

theorem grid_card (g : onGrid N Γ) : (residueSet N Γ).card=Γ.card := by
  have pos : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have inj : Function.Injective (fun y : ZMod N => (y.val:ℝ)/N) := by
    intro x y e
    apply ZMod.val_injective
    exact_mod_cast (div_left_inj' pos).mp e
  exact (card_image_of_injective _ inj).symm.trans (congrArg Finset.card (grid_image g))

def spectrum (Γ : Finset ℝ) : Set ℝ :=
  {s | ∃ γ ∈ Γ, ∃ k : ℤ, s=(Γ.card:ℝ)*(γ+k)}

theorem grid_spectrum (g : onGrid N Γ) :
    Line.frequencies (1/(Γ.card:ℝ)) (residueSet N Γ)=spectrum Γ := by
  ext s
  constructor
  · rintro ⟨y,m,k,rfl⟩
    refine ⟨_,(mem_filter.mp m).2,k,?_⟩
    rw [Line.freq,one_div,div_inv_eq_mul,mul_comm]
  rintro ⟨γ,m,k,e⟩
  rw [← grid_image g] at m
  obtain ⟨y,my,rfl⟩ := mem_image.mp m
  exact ⟨y,my,k,by rw [e,Line.freq,one_div,div_inv_eq_mul,mul_comm]⟩

end OrderFour.Statement
