import OrderFour.Shears

/- A direct check of the two deformations in (2.1). No digit process
or projection data are used. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour
open Finset
variable {N k : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem weighted_zero (eq : N=4*k) {x z : ZMod N} (ne : lowBit x ≠ lowBit z)
    (hz : mask B (x-z) = 0) (w : ℕ → ℂ) :
    ∑ y ∈ B, ZMod.stdAddChar (y*(x-z)) * w (lowBit y) = 0 := by
  let f (y : ZMod N) := ZMod.stdAddChar (y*(x-z)) * w (lowBit y)
  have vanish (b : ℕ) : ∑ y ∈ B with lowBit y = b, f y = 0 := by
    rw [← zero_mul (w b),← separate eq ne hz b,sum_mul]
    refine sum_congr rfl fun y hy => ?_
    unfold f
    rw [(mem_filter.mp hy).2]
  have e : (B.filter fun y => ¬lowBit y = 0) = B.filter fun y => lowBit y = 1 := by
    apply filter_congr
    intro y _
    unfold lowBit
    omega
  rw [← sum_filter_add_sum_filter_not B (fun y => lowBit y = 0) f,e,vanish,vanish,zero_add]

def twisted (w : ℕ → ℕ → ℂ) (x y : ZMod N) :=
  ZMod.stdAddChar (x*y) * w (lowBit x) (lowBit y)

def GramRows (A B : Finset (ZMod N)) (F : ZMod N → ZMod N → ℂ) : Prop :=
  ∀ x ∈ A, ∀ z ∈ A, ∑ y ∈ B, F x y * star (F z y) =
    if x=z then (B.card:ℂ) else 0

theorem star_char (x : ZMod N) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

theorem Spectral.twistRows (sp : Spectral A B) (eq : N=4*k)
    (w : ℕ → ℕ → ℂ) (unit : ∀ i j, w i j * star (w i j) = 1) :
    GramRows A B (twisted w) := by
  intro x hx z hz
  let v := fun j => w (lowBit x) j * star (w (lowBit z) j)
  have term (y : ZMod N) : twisted w x y * star (twisted w z y) =
      ZMod.stdAddChar (y*(x-z)) * v (lowBit y) := by
    unfold twisted v
    rw [star_mul,star_char,mul_comm (star _),mul_mul_mul_comm,← AddChar.map_add_eq_mul,
      mul_sub,sub_eq_add_neg,mul_comm x,mul_comm z]
  simp_rw [term]
  by_cases e : lowBit x = lowBit z
  · have vv (n) : v n = 1 := by unfold v; rw [e,unit]
    simp_rw [vv,mul_one]
    split
    next he => simp [he,AddChar.map_zero_eq_one]
    next he => exact sp.symm.2.2 _ hx _ hz he
  · rw [if_neg (show x ≠ z from fun ne => e (congrArg lowBit ne))]
    exact weighted_zero eq e (sp.symm.2.2 x hx z hz (fun ne => e (congrArg lowBit ne))) v

theorem Spectral.twistBoth (sp : Spectral A B) (eq : N=4*k)
    (w : ℕ → ℕ → ℂ) (unit : ∀ i j, w i j * star (w i j) = 1) :
    GramRows A B (twisted w) ∧ GramRows B A (fun y x => twisted w x y) := by
  refine ⟨sp.twistRows eq w unit,?_⟩
  have rev := sp.symm.twistRows eq (fun j i => w i j) (fun j i => unit i j)
  have e : (fun y x : ZMod N => twisted w x y) = twisted (fun j i => w i j) := by
    funext y x
    unfold twisted
    rw [mul_comm x]
  rwa [e]

/-- e=false deletes the phase i^(low*low). The other deformation
also multiplies the same entries by -1. -/
def shearPhase (e : Bool) (i j : ℕ) : ℂ :=
  if i*j=1 then (if e then Complex.I else -Complex.I) else 1

theorem phase_unit (e : Bool) (i j : ℕ) :
    shearPhase e i j * star (shearPhase e i j) = 1 := by
  by_cases h : i*j=1 <;> cases e <;>
    simp [shearPhase,h,← starRingEnd_apply,Complex.conj_I,Complex.I_mul_I]

theorem Spectral.shears (sp : Spectral A B) (eq : N=4*k) (e : Bool) :
    GramRows A B (twisted (shearPhase e)) ∧
    GramRows B A (fun y x => twisted (shearPhase e) x y) :=
  sp.twistBoth eq _ (phase_unit e)

end OrderFour
