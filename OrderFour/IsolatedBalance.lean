import OrderFour.Isolate
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {a' b' : ZMod N}

variable {S V : Finset (ZMod N)} {eq : N=4*M}


theorem score_balance (eq : N=4*M) {l : ℕ} (d : ZMod N → Fin l)
    (ha : EqualCounts S d (score e M a' w)) (hb : EqualCounts S d (score e M b' w))
    (iso : ∀ y ∈ S, score e M a' b' y=score e M a' b' x → colour eq y=colour eq x) :
    Balanced (patch eq S (colour eq x)) d := by
  let z := score e M a' b' x
  let v := fun y => score e M a' w y + z*score e M b' w y
  have sum (i) : (∑ y ∈ S with d y=i, v y)=
      (∑ y ∈ S with d y=i, score e M a' w y)+z*(∑ y ∈ S with d y=i, score e M b' w y) := by
    rw [mul_sum,← sum_add_distrib]
  have same : EqualCounts S d v := fun i j => by rw [sum,sum,ha i j,hb i j]
  have law (y) : score e M a' b' y*score e M b' w y=score e M a' w y := by
    unfold score
    rw [← mul_assoc,mul_assoc (colourSign M e y a'),sign_square,mul_one]
  have val (y) (hy : y ∈ S) :
      v y=if colour eq y=colour eq x then 2*score e M a' w x else 0 := by
    unfold v
    split
    next h =>
      rw [flat_score eq e a' w h,flat_score eq e b' w h]
      unfold z
      rw [law,two_mul]
    next h =>
      have ne : score e M a' b' y ≠ z := fun k => h (iso y hy k)
      have e1 := score_values M e y a' b'
      have e2 : z=1 ∨ z= -1 := score_values M e x a' b'
      have k : z= -score e M a' b' y := by omega
      rw [k,neg_mul,law,add_neg_cancel]
  have total (i) : (∑ y ∈ S with d y=i, v y) =
      (((patch eq S (colour eq x)).filter (fun y => d y=i)).card:ℤ)*(2*score e M a' w x) := by
    rw [sum_congr rfl (fun y hy => val y (mem_filter.mp hy).1),← sum_filter,
      filter_filter,patch,filter_filter]
    simp only [and_comm, sum_const,nsmul_eq_mul]
  intro i j
  have h := same i j
  rw [total,total] at h
  have nz : 2*score e M a' w x≠0 := mul_ne_zero (by decide) (sign_nonzero _ _ _ _ _)
  exact Int.ofNat_inj.mp (mul_right_cancel₀ nz h)

omit [NeZero N] in
theorem rich_pair {l n : ℕ} {r : ZMod N → Fin l} {s : ZMod N → Fin n}
    (hp : 2<l) (hq : 2<n) (ne : S.Nonempty)
    (left : Balanced S r) (right : Balanced S s) :
    ∃ x ∈ S, ∃ y ∈ S, r x≠r y ∧ s x≠s y := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨z,hz,k,_⟩ := left.avoids ⟨_,hx⟩ hp (r x) (r x)
  obtain ⟨w,hw,h,_⟩ := right.avoids ⟨_,hx⟩ hq (s x) (s x)
  exact cross_pair r s z x w x hz hx hw hx k h

end OrderFour.Advance
