import OrderFour.NativeMatrix
set_option autoImplicit false
noncomputable section
namespace OrderFour.Reduction
open Matrix Finset
variable {N M k : ℕ} [NeZero N] {A B : Finset (ZMod N)}

def scale (σ : ↥A ≃ ↥B) (odd : Odd k) (g : ZMod N → Bool) : Op A :=
  diagonal fun i => if g (σ i).val then ⟨_,inverse_mem odd⟩ else 0

def transport (σ : ↥A ≃ ↥B) (odd : Odd k) (e : Bool) (g : ZMod N → Bool) : Op A :=
  raw σ e * scale σ odd g * backward σ e

theorem reduce_transport (σ : ↥A ≃ ↥B) (odd : Odd k) (g : ZMod N → Bool) :
    red A (transport σ odd true g) = red A (transport σ odd false g) := by
  simp only [transport,map_mul,red_raw,red_back]

theorem on_different (σ : ↥A ≃ ↥B) (sp : Spectral A B) (eq : N=4*M)
    (odd : Odd k) (e : Bool) (i j : ↥A)
    (ne : Filtering.bit i.val ≠ Filtering.bit j.val) :
    transport σ odd e Filtering.bit i j = 0 := by
  have bits : lowBit i.val ≠ lowBit j.val := by
    intro h
    exact ne (by unfold Filtering.bit;rw [h])
  let w := fun n : ℕ => if n = 1 then
    shearPhase e (lowBit i.val) n * star (shearPhase e (lowBit j.val) n) * (k:ℂ)⁻¹ else 0
  have z := weighted_zero eq bits
    (sp.symm.2.2 i.val i.property j.val j.property (fun he => ne (congrArg Filtering.bit he))) w
  rw [← sum_coe_sort B,← Equiv.sum_comp σ] at z
  apply Subtype.ext
  change evalC A (transport σ odd e Filtering.bit) i j = 0
  rw [transport,map_mul,map_mul,mul_apply]
  refine Eq.trans (sum_congr rfl fun l _ => ?_) z
  have hval : evalC A (scale σ odd Filtering.bit) =
      diagonal (fun l => if lowBit (σ l).val = 1 then (k:ℂ)⁻¹ else 0) := by
    ext r s
    rw [evalC,RingHom.mapMatrix_apply,map_apply,scale]
    by_cases rs : r=s
    · subst s
      rw [diagonal_apply_eq,diagonal_apply_eq]
      by_cases lt : lowBit (σ r).val=1
      · rw [if_pos lt,if_pos (by simp [Filtering.bit,lt])];rfl
      · rw [if_neg lt,if_neg (by simp [Filtering.bit,lt]),map_zero]
    · rw [diagonal_apply_ne _ rs,diagonal_apply_ne _ rs,map_zero]
  rw [hval,Matrix.mul_diagonal]
  change twisted (shearPhase e) i.val (σ l).val *
    (if lowBit (σ l).val=1 then (k:ℂ)⁻¹ else 0) *
    star (twisted (shearPhase e) j.val (σ l).val) =
    ZMod.stdAddChar ((σ l).val * (i.val-j.val)) * w (lowBit (σ l).val)
  unfold w twisted
  rw [star_mul,star_char,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,
    mul_comm i.val,mul_comm j.val]
  split <;> ring

theorem commute_low (σ : ↥A ≃ ↥B) (sp : Spectral A B) (eq : N=4*M)
    (odd : Odd k) (e : Bool) :
    lo A * transport σ odd e Filtering.bit = transport σ odd e Filtering.bit * lo A := by
  ext i j
  rw [lo,indicator,diagonal_mul,mul_diagonal]
  by_cases test : Filtering.bit i.val = Filtering.bit j.val
  · rw [test,mul_comm]
  · rw [on_different σ sp eq odd e i j test,mul_zero,zero_mul]

theorem zero_gram (σ : ↥A ≃ ↥B) (sp : Spectral A B) (eq : N=4*M)
    (even : 2 ∣ A.card) (odd : Odd k) (e : Bool) (g : ZMod N → Bool) :
    red A (transport σ odd e g) * red A (raw σ e) = 0 := by
  rw [transport,map_mul,mul_assoc,reduced_orthogonal σ sp eq even,mul_zero]

end OrderFour.Reduction
