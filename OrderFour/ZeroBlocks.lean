import OrderFour.DualMask
set_option autoImplicit false
noncomputable section
namespace OrderFour.Direct
open Finset Rect Filtering
open scoped Classical
variable {N M : ℕ} [NeZero N]
variable {A B D R W T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ} {e : Bool}
open Reduction Matrix
variable {f : ↥A → ↥B → Bool} (σ : ↥A ≃ ↥B)

theorem forward_gram (sp : Spectral A B) (eq : N=4*M) (e : Bool) :
    raw σ e * backward σ e = (A.card:Op A) := by
  apply eval_inj
  rw [map_mul,map_natCast]
  ext i j
  rw [Matrix.mul_apply,Matrix.natCast_apply]
  have h := (Pairing.signed sp eq e).row.gram i.val i.property j.val j.property
  rw [← sum_coe_sort B,← Equiv.sum_comp σ] at h
  change (∑ k : ↥A, twisted (shearPhase e) i.val (σ k).val *
    star (twisted (shearPhase e) j.val (σ k).val)) = _
  rw [h,sp.2.1]
  by_cases d : i=j
  · subst j; simp
  · rw [if_neg d,if_neg (show i.val ≠ j.val from fun t => d (Subtype.ext t)),Nat.cast_zero]

theorem masked_rows (f : ↥A → ↥B → Bool) (e : Bool) (i j : ↥A) :
    coeffs.subtype ((cut σ e f * backward σ e) i j) =
      ∑ t : ↥B, (if f i t then twisted (shearPhase e) i.val t.val else 0) *
        star (twisted (shearPhase e) j.val t.val) := by
  rw [Matrix.mul_apply,map_sum,← Equiv.sum_comp σ]
  refine sum_congr rfl fun t _ => ?_
  rw [map_mul,cut,of_apply]
  split
  · rfl
  · rw [map_zero,zero_mul,zero_mul]

theorem masked_cols (f : ↥A → ↥B → Bool) (e : Bool) (i j : ↥A) :
    coeffs.subtype ((backward σ e * cut σ e f) i j) =
      ∑ x : ↥A, (if f x (σ j) then twisted (shearPhase e) x.val (σ j).val else 0) *
        star (twisted (shearPhase e) x.val (σ i).val) := by
  rw [Matrix.mul_apply,map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_mul,mul_comm,cut,of_apply]
  split
  · rfl
  · rw [map_zero,zero_mul,zero_mul]

theorem row_zeros (eq : N=4*M) (sp : Spectral A B)
    (c : Cover A B e f) (d : Cover B A e (rev f)) (x z : ↥A)
    (diff : Selections.highBit x.val ≠ Selections.highBit z.val) :
    (cut σ e (other f) * backward σ e) x z=0 := by
  by_cases b : bit x.val=bit z.val
  · have t : (cut σ e f * backward σ e) x z=0 := by
      apply coeffs.subtype_injective
      rw [masked_rows,map_zero]
      exact c.rowsZero eq sp x z b diff
    have full := congrArg (fun V : Op A => V x z) (forward_gram σ sp eq e)
    have ne : x≠z := fun h => diff (by rw [h])
    change (raw σ e * backward σ e) x z = (A.card:Op A) x z at full
    rw [cut_sum σ e f,add_mul,Matrix.add_apply,t,add_zero,Matrix.natCast_apply,
      if_neg ne,Nat.cast_zero] at full
    exact full
  · apply coeffs.subtype_injective
    rw [masked_rows,map_zero]
    have l := d.colsZero eq sp.symm x z b
    refine Eq.trans (sum_congr rfl fun y _ => ?_) l
    change (if !(f x y) then twisted _ x.val y.val else 0)*star (twisted _ z.val y.val) =
      (if !(f x y) then twisted _ y.val x.val else 0)*star (twisted _ y.val z.val)
    have sym (s t : ZMod N) : twisted (shearPhase e) s t = twisted (shearPhase e) t s :=
      congrArg coeffs.subtype (entry_swap e s t)
    rw [sym x.val y.val,sym z.val y.val]

theorem col_zeros (eq : N=4*M) (sp : Spectral A B) (c : Cover A B e f)
    (x z : ↥A) (ne : bit (σ x).val ≠ bit (σ z).val) :
    (backward σ e * cut σ e (other f)) x z=0 := by
  have t : (backward σ e * cut σ e f) x z=0 := by
    apply coeffs.subtype_injective
    rw [masked_cols,map_zero]
    exact c.colsZero eq sp _ _ (Ne.symm ne)
  have full := congrArg (fun V : Op A => V x z) (orthogonal σ sp eq e)
  have neq : x≠z := fun h => ne (by rw [h])
  change (backward σ e*raw σ e) x z = (A.card:Op A) x z at full
  rw [cut_sum σ e f,mul_add,Matrix.add_apply,t,add_zero,Matrix.natCast_apply,
    if_neg neq,Nat.cast_zero] at full
  exact full

omit [NeZero N] in
theorem comm (g : ↥A → Bool) (V : Op A) (off : ∀ x z, g x ≠ g z → V x z=0) :
    indicator g * V=V*indicator g := by
  apply Matrix.ext
  intro i j
  rw [indicator,diagonal_mul,mul_diagonal]
  by_cases n : g i=g j
  · rw [n,mul_comm]
  · rw [off i j n,mul_zero,zero_mul]

omit [NeZero N] in
theorem cancel_count (ne : A.Nonempty) (X Y : Op A)
    (eq : X*(A.card:Op A)=Y*(A.card:Op A)) : X=Y := by
  have unit : (A.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ne).ne'
  have same := congrArg (evalC A) eq
  rw [map_mul,map_mul,map_natCast,← Nat.cast_comm,← Nat.cast_comm,← nsmul_eq_mul,← nsmul_eq_mul] at same
  apply eval_inj
  ext i j
  have e := congrArg (fun V : Matrix A A ℂ => V i j) same
  change (A.card • evalC A X) i j = (A.card • evalC A Y) i j at e
  rw [Matrix.smul_apply,Matrix.smul_apply,nsmul_eq_mul,nsmul_eq_mul] at e
  exact mul_left_cancel₀ unit e

end OrderFour.Direct
