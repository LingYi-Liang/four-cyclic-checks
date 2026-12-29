import OrderFour.FourthWeights
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

open Rect Contrast
variable {N M p a b : ℕ} [NeZero N] {A B : Finset (ZMod N)} {d : ZMod N}


variable {n : ℕ} [NeZero n]

def signed (B : Finset (ZMod N)) (eq : N=4*M) (b : Bool) (d : ZMod N)
    (x : ZMod n) :=
  ∑ y ∈ B with (y.val:ZMod n)=x, mark eq b d y

omit [NeZero n] in
theorem fourth_zero (eq : N=4*M) (odd : Odd M) (zero : mask B d=0) (b : Bool) :
    ∑ y ∈ B, (mark eq b d y:ℂ) * ZMod.stdAddChar (horiz M d)^y.val=0 := by
  have z := odd_zero eq zero
  unfold mask at zero
  simp_rw [fourth_split eq odd d,add_mul,mul_assoc (fourth N M)] at zero
  simp_rw [fourth_twist eq odd d,sub_mul,mul_assoc (fourth N M)] at z
  rw [sum_add_distrib,← mul_sum] at zero
  rw [sum_sub_distrib,← mul_sum] at z
  cases b
  · linear_combination (zero+z)/2
  · have nz : fourth N M ≠ 0 := by
      have h := fourth_square eq odd
      intro t;rw [t] at h;norm_num at h
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination (zero-z)/2

theorem fourth_coeff (eq : N=4*M) (odd : Odd M) (zero : mask B d=0) (b : Bool)
    (order : addOrderOf (4 • d)=n) :
    coeff (signed B eq b d : ZMod n → ℤ) 1=0 := by
  have p := primitiveChar (horiz M d)
  rw [horiz_order eq odd,order] at p
  let w := fun y : ↥B => mark eq b d y.val
  let v := fun y : ↥B => y.val.val
  have hm : (signed B eq b d : ZMod n → ℤ)=groupWeight w v := by
    funext x
    rw [signed,sum_filter,← sum_coe_sort B,groupWeight,sum_filter]
  rw [hm]
  apply weighted w v p
  have t := fourth_zero eq odd zero b
  rwa [← sum_coe_sort B] at t

theorem fourth_comparison (eq : N=4*M) (odd : Odd M) (zero : mask B d=0) (b0 : Bool)
    (order : addOrderOf (4 • d)=n) (hp : p.Prime) (hq : q.Prime)
    (size : n=p^a*q^b)
    (l r : ZMod n) (pl : p • l=0) (qr : q • r=0)
    (ln : l≠0) (rn : r≠0) :
    Tables.Square (signed B eq b0 d) l r := by
  have ck := fourth_coeff eq odd zero b0 order
  have dif := (Contrast.compare _ [l,r] (by
    intro t pt dt
    rw [size,pt.dvd_mul] at dt
    rcases dt with h|h
    · obtain h := ((Nat.dvd_prime hp).mp (pt.dvd_of_dvd_pow h)).resolve_left pt.ne_one
      subst t
      exact ⟨l,by simp,by rwa [← nsmul_eq_mul]⟩
    · obtain h := ((Nat.dvd_prime hq).mp (pt.dvd_of_dvd_pow h)).resolve_left pt.ne_one
      subst t
      exact ⟨r,by simp,by rwa [← nsmul_eq_mul]⟩)
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> assumption)).mp ck
  intro x
  have z := congrFun dif x
  simp only [differences,diff,Pi.zero_apply] at z
  omega

theorem single_comparison (eq : N=4*M) (odd : Odd M) (zero : mask B d=0)
    (b : Bool) (order : addOrderOf (4 • d)=n) (hp : p.Prime)
    (size : n=p^a) (l : ZMod n) (pl : p • l=0) (ne : l≠0) (x : ZMod n) :
    signed B eq b d x=signed B eq b d (x+l) := by
  have ck := fourth_coeff eq odd zero b order
  have dif := (Contrast.compare _ [l] (by
    intro t pt dt
    rw [size] at dt
    have h := ((Nat.dvd_prime hp).mp (pt.dvd_of_dvd_pow dt)).resolve_left pt.ne_one
    subst t
    exact ⟨l,by simp,by rwa [← nsmul_eq_mul]⟩)
    (by simp [ne])).mp ck
  exact sub_eq_zero.mp (congrFun dif x)

end OrderFour.Ternary
