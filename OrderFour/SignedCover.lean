import OrderFour.Panel
set_option autoImplicit false
noncomputable section
namespace OrderFour.Direct
open Finset Rect Filtering
open scoped Classical
variable {N M : ℕ} [NeZero N]
variable {A B D R W T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ} {e : Bool}
open Reduction
variable {f : ↥A → ↥B → Bool}

/-- High changes are counted with a plus or minus sign. For the
transpose this is the cover by low changes. -/
structure Cover (A B : Finset (ZMod N)) (e : Bool) (f : ↥A → ↥B → Bool) where
  n : ℕ
  rows : Fin n → Finset (ZMod N)
  cols : Fin n → Finset (ZMod N)
  coeff : Fin n → ℤ
  panel : ∀ i, Panel A B e (rows i) (cols i)
  total : ∀ x y, (∑ i, if x.val ∈ rows i ∧ y.val ∈ cols i then coeff i else 0) =
    if f x y then (1:ℤ) else 0

variable (c : Cover A B e f)
include c

theorem Cover.expand {K : Type*} [Ring K] (x : ↥A) (y : ↥B) (t : K) :
    (if f x y then t else 0) =
    ∑ i, (c.coeff i : K) * if x.val ∈ c.rows i ∧ y.val ∈ c.cols i then t else 0 := by
  have h := congrArg (fun n : ℤ => (n:K)) (c.total x y)
  simp only [Int.cast_sum,apply_ite Int.cast,Int.cast_zero,Int.cast_one] at h
  calc
    _ = (if f x y then (1:K) else 0) * t := by split <;> simp
    _ = _ := by
      rw [← h,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp

theorem Cover.rowsZero (eq : N=4*M) (sp : Spectral A B) (x z : ↥A)
    (same : bit x.val=bit z.val) (diff : Selections.highBit x.val ≠ Selections.highBit z.val) :
    (∑ y : ↥B, (if f x y then twisted (shearPhase e) x.val y.val else 0) *
      star (twisted (shearPhase e) z.val y.val)) = 0 := by
  simp_rw [c.expand,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  have aux := (c.panel i).rowOff (Pairing.signed sp eq e) z.property diff same
  rw [← sum_coe_sort B] at aux
  simp_rw [mul_assoc]
  rw [← mul_sum]
  exact mul_eq_zero_of_right _ aux

theorem Cover.colsZero (eq : N=4*M) (sp : Spectral A B) (y w : ↥B)
    (ne : bit y.val ≠ bit w.val) :
    (∑ x : ↥A, (if f x y then twisted (shearPhase e) x.val y.val else 0) *
      star (twisted (shearPhase e) x.val w.val)) = 0 := by
  simp_rw [c.expand,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  have aux := (c.panel i).colOff (Pairing.signed sp eq e) w.property ne
  rw [← sum_coe_sort A] at aux
  simp_rw [mul_assoc]
  rw [← mul_sum]
  exact mul_eq_zero_of_right _ aux

theorem Cover.direction (eq : N=4*M) (sp : Spectral A B) (x : ↥A) (y : ↥B) :
    (∑ z : ↥A, if Selections.highBit z.val then
      (if f z y then term B x.val y.val z.val else 0) else 0) =
        if f x y then reduce (entry false x.val y.val) else 0 := by
  have expand' (z : ↥A) :
      (if Selections.highBit z.val then (if f z y then term B x.val y.val z.val else 0) else 0) =
      ∑ i, (c.coeff i:Residue) * if y.val ∈ c.cols i then
        (if z.val ∈ c.rows i ∧ Selections.highBit z.val then term B x.val y.val z.val else 0)
        else 0 := by
    rw [c.expand]
    split
    next t =>
      refine sum_congr rfl fun i _ => ?_
      by_cases e : y.val ∈ c.cols i <;> simp [e,t]
    next t => simp [t]
  simp_rw [expand']
  rw [sum_comm,c.expand]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  by_cases h : y.val ∈ c.cols i
  · simp only [h,if_true,and_true]
    have r := c.panel i
    have le : c.rows i ⊆ A := r.high.rows
    have read := r.read eq sp x.property h
    have same : A.filter (fun z => z ∈ c.rows i ∧ Selections.highBit z) =
        (c.rows i).filter (fun z => Selections.highBit z) := by
      rw [← filter_filter,filter_mem_eq_inter,inter_eq_right.mpr le]
    unfold projected at read
    rw [← same,sum_filter,← sum_coe_sort A] at read
    rw [read]
  · simp [h]

end OrderFour.Direct
