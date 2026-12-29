import OrderFour.PrimeSamples
import OrderFour.Heights
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast
variable [NeZero p]

variable {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {r : ℕ}

structure Aligned (M q b r : ℕ) (D : Finset (ZMod N)) (π : ZMod N →+* ZMod (p^a))
    (j : Fin a) (y w : ZMod N) : Prop where
  hp : p.Prime
  cop : Nat.Coprime p q
  eq : N=4*M
  size : M=p^a*q^b
  odd : Odd M
  rows : ∀ x ∈ D, ∀ z ∈ D, Same p j.rev.val x z ∧ Same q (b-r) x z
  left : Same p j.val y w
  right : Same q r y w
  change : ¬Same p (j.val+1) y w

variable (h : Aligned M q b r D π j y w)

omit [NeZero N] [NeZero p] in
theorem horiz_mul (M : ℕ) (x y : ZMod N) : x*horiz M y=horiz M (x*y) := by
  simp only [horiz,nsmul_eq_mul,mul_sub,mul_left_comm]

include h

omit [NeZero N] [NeZero p] in
theorem Aligned.dv : p^a ∣ N := by
  rw [h.eq,h.size];exact dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _

omit [NeZero p] in
theorem Aligned.killed (hx : x ∈ D) (hz : z ∈ D) :
    p • ((x-z)*horiz M (y-w))=0 := by
  rw [nsmul_eq_mul,← mul_assoc,horiz_mul]
  apply horiz_cancel h.eq h.odd
  obtain ⟨l,t⟩ := h.rows _ hx _ hz
  rw [h.size,Nat.cast_mul]
  apply ((h.cop.pow _ _).cast (R:=ZMod N)).mul_dvd
  · have a0 : (p:ZMod N)^(j.rev.val+1) ∣ (p:ZMod N)*(x-z) := by
      rw [pow_succ']; exact mul_dvd_mul dvd_rfl l
    rw [Nat.cast_pow,show a=j.rev.val+1+j.val by rw [Fin.val_rev];omega,pow_add]
    exact mul_dvd_mul a0 h.left
  · rw [Nat.cast_pow]
    have low : (q:ZMod N)^(b-r) ∣ (p:ZMod N)*(x-z) := dvd_mul_of_dvd_right t _
    exact (pow_dvd_pow _ (show b≤b-r+r by omega)).trans
      (by rw [pow_add];exact mul_dvd_mul low h.right)

theorem Aligned.kernel (hx : x ∈ D) (hz : z ∈ D) :
    (x-z)*horiz M (y-w)=0 ↔ digitsOf π x j.rev.val=digitsOf π z j.rev.val := by
  have div := h.dv
  obtain ⟨l,t⟩ := h.rows _ hx _ hz
  rw [horiz_mul]
  constructor
  · intro zero
    by_contra diff
    have ord := digit_order (M:=4*q^b) h.hp (by rw [h.eq,h.size];ring) l diff
    have e : (4*q^b) • ((y-w)*(x-z))=0 := by
      rw [mul_comm (y-w),mul_smul,smul_comm (4:ℕ) (q^b),← four_horiz h.eq,zero,smul_zero,smul_zero]
    rw [Small.acts,← addOrderOf_dvd_iff_nsmul_eq_zero,ord] at e
    obtain ⟨k,hk⟩ := e
    apply h.change
    exact ⟨↑k,by rw [← Nat.cast_pow,← Nat.cast_mul,← hk,ZMod.natCast_zmod_val]⟩
  intro same
  apply horiz_cancel h.eq h.odd
  rw [h.size,Nat.cast_mul]
  apply ((h.cop.pow _ _).cast (R:=ZMod N)).mul_dvd
  · rw [Nat.cast_pow]
    exact (one_deeper π j div l same).product h.left (by omega)
  · rw [Nat.cast_pow]
    exact t.product h.right (by omega)

theorem Aligned.uniform (ne : D.Nonempty)
    (zero : corr (twisted (shearPhase e)) D y w=0) :
    EqualCounts D (fun x => digitsOf π x j.rev.val)
      (fun x => colourSign M e x y*colourSign M e x w) := by
  obtain ⟨u,hu⟩ := ne
  have dv : p ∣ N := (dvd_pow_self _ (show a≠0 by have := j.isLt;omega)).trans h.dv
  refine prime_samples h.hp dv (fun x => (x-u)*horiz M (y-w)) _ _
    (fun _ hx => h.killed hx hu) ?_ (signed_samples h.eq h.odd u zero)
  intro x hx z hz
  rw [← sub_eq_zero,← sub_mul,sub_sub_sub_cancel_right]
  exact h.kernel hx hz

end OrderFour.Advance
