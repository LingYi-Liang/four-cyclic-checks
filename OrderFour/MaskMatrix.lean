import OrderFour.SignedCover
set_option autoImplicit false
noncomputable section
namespace OrderFour.Direct
open Finset Rect Filtering
open scoped Classical
variable {N M : ℕ} [NeZero N]
variable {A B D R W T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ} {e : Bool}
open Reduction Matrix
variable {f : ↥A → ↥B → Bool} (σ : ↥A ≃ ↥B)

def cut (e : Bool) (f : ↥A → ↥B → Bool) : Op A :=
  Matrix.of fun i j => if f i (σ j) then entry e i.val (σ j).val else 0

def colBit (g : ZMod N → Bool) : Op A := indicator fun i => g (σ i).val

def other (f : ↥A → ↥B → Bool) (i : ↥A) (j : ↥B) := !(f i j)
def rev (f : ↥A → ↥B → Bool) (j : ↥B) (i : ↥A) := !(f i j)

theorem cut_sum (e : Bool) (f : ↥A → ↥B → Bool) :
    raw σ e = cut σ e (other f) + cut σ e f := by
  apply Matrix.ext
  intro i j
  cases b : f i (σ j) <;> simp [raw,cut,other,b]

theorem red_cut (f : ↥A → ↥B → Bool) (e : Bool) (i j : ↥A) :
    red A (cut σ e f) i j = if f i (σ j) then reduce (entry false i.val (σ j).val) else 0 := by
  change reduce (if f i (σ j) then entry e i.val (σ j).val else 0) = _
  cases e <;> split <;> simp [entry_same]

omit [NeZero N] in
theorem red_indicator (g : ↥A → Bool) :
    red A (indicator g) = diagonal (fun i => if g i then (1:Residue) else 0) := by
  ext i j
  rw [red,RingHom.mapMatrix_apply,Matrix.map_apply,indicator]
  by_cases h : i=j
  · subst j;rw [diagonal_apply_eq,diagonal_apply_eq];split <;> simp
  · rw [diagonal_apply_ne _ h,diagonal_apply_ne _ h,map_zero]

theorem coeff_eq (e : Bool) (x z : ↥A) :
    (red A (raw σ e) * red A (colBit σ bit) * red A (backward σ e)) x z =
      reducedK B x.val z.val := by
  have u : red A (raw σ e)=red A (raw σ false) := by cases e; rfl; exact red_raw _
  have v : red A (backward σ e)=red A (backward σ false) := by cases e; rfl; exact red_back _
  rw [u,v,colBit,red_indicator,mul_apply,reducedK,oddCols,sum_filter,← sum_coe_sort B,
    ← Equiv.sum_comp σ]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal]
  change reduce (entry false x.val (σ i).val) * (if bit (σ i).val then 1 else 0) *
    reduce (adj false z.val (σ i).val) = _
  split <;> simp_all only [mul_one,mul_zero,zero_mul]

theorem low_commute (eq : N=4*M) (sp : Spectral A B) (e : Bool) :
    red A (lo A)*(red A (raw σ e)*red A (colBit σ bit)*red A (backward σ e)) =
     (red A (raw σ e)*red A (colBit σ bit)*red A (backward σ e))*red A (lo A) := by
  ext i j
  rw [lo,red_indicator,diagonal_mul,mul_diagonal,coeff_eq]
  by_cases n : bit i.val=bit j.val
  · rw [n,mul_comm]
  · rw [low_support eq sp i.property j.property n,mul_zero,zero_mul]

theorem Cover.forward (eq : N=4*M) (sp : Spectral A B) (c : Cover A B e f) :
    red A (cut σ e f) =
      (red A (raw σ e)*red A (colBit σ bit)*red A (backward σ e))*
        red A (indicator (fun i : ↥A => Selections.highBit i.val))*red A (cut σ e f) := by
  ext i j
  rw [red_cut,← c.direction eq sp i (σ j),mul_apply,red_indicator]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_diagonal,coeff_eq,red_cut]
  by_cases m : Selections.highBit x.val = true <;> by_cases n : f x (σ j) = true <;>
    simp [m,n,term,mul_comm]

end OrderFour.Direct
