import OrderFour.Horizontal
import OrderFour.Neighbours

/- Prefix depths are congruences in ZMod N. Working modulo N avoids
arbitrary representatives when the difference is negative. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Rect
open Finset
variable {N M p q a b i j : ℕ} {A B C R T : Finset (ZMod N)}
variable {u v : ZMod N} {e : Bool}

def Same (p i : ℕ) (x y : ZMod N) := (p:ZMod N)^i ∣ x-y

theorem Same.before {x y : ZMod N} (h : Same p i x y) (l : j ≤ i) : Same p j x y :=
  dvd_trans (pow_dvd_pow _ l) h

theorem Same.symm {x y : ZMod N} (h : Same p i x y) : Same p i y x := by
  unfold Same
  rw [← neg_sub]
  exact dvd_neg.mpr h

theorem Same.product {x y : ZMod N} (h : Same p i x y) (t : Same p j u v)
    (l : a ≤ i+j) : (p:ZMod N)^a ∣ (x-y)*(u-v) := by
  apply dvd_trans (pow_dvd_pow _ l)
  rw [pow_add]
  exact mul_dvd_mul h t

variable [NeZero N]

theorem sign_on_prefix (eq : N=4*M) (odd : Odd M) (e : Bool)
    (ne : C.Nonempty) (div : ∀ x ∈ C, ∀ z ∈ C, (M:ZMod N) ∣ (x-z)*(u-v)) :
    UpToSign (twisted (shearPhase e)) C u v := by
  obtain ⟨z,hz⟩ := ne
  let c := ZMod.stdAddChar (horiz M (u-v)) ^ z.val
  have nz : c ≠ 0 := pow_ne_zero _ (by
    intro h
    have bad := character_unit (horiz M (u-v))
    rw [h,zero_mul] at bad
    exact zero_ne_one bad)
  refine ⟨c,nz,fun x hx => ?_⟩
  have sym (y w : ZMod N) : twisted (shearPhase e) y w = twisted (shearPhase e) w y := by
    unfold twisted shearPhase
    rw [mul_comm y,mul_comm (lowBit y)]
  have equal : ZMod.stdAddChar (horiz M (u-v)) ^ x.val = c := by
    have h : (x-z)*horiz M (u-v) = 0 := by
      obtain ⟨w,hw⟩ := div x hx z hz
      have g := odd_kills eq odd w
      rw [nsmul_eq_mul] at g
      unfold horiz at g ⊢
      simp only [nsmul_eq_mul] at g ⊢
      rw [mul_sub,mul_left_comm (x-z),hw]
      rw [mul_sub,mul_left_comm (M:ZMod N)] at g
      exact g
    unfold c
    rw [← AddChar.map_nsmul_eq_pow,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,nsmul_eq_mul,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [sub_mul,sub_eq_zero] at h
    rw [h]
  rw [sym x u,sym x v,ratio eq odd,equal,Int.cast_mul,cast_sign eq odd,cast_sign eq odd]
  rcases vertical_sign eq odd e u x with h1|h1 <;>
    rcases vertical_sign eq odd e v x with h2|h2 <;> simp [h1,h2]

theorem sign_on_grid (eq : N=4*(p^a*q^b)) (h : Primes p q) (e : Bool)
    (ne : C.Nonempty)
    (d : ∀ x ∈ C, ∀ z ∈ C, (p:ZMod N)^a ∣ (x-z)*(u-v) ∧
      (q:ZMod N)^b ∣ (x-z)*(u-v)) : UpToSign (twisted (shearPhase e)) C u v := by
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  apply sign_on_prefix eq odd e ne
  intro x hx z hz
  rw [Nat.cast_mul]
  have hv := d x hx z hz
  exact ((h.pq.pow a b).cast (R:=ZMod N)).mul_dvd
    (by simpa only [Nat.cast_pow] using hv.1) (by simpa only [Nat.cast_pow] using hv.2)

/-- An odd row support already exhausts the whole column prefix class. -/
theorem Saturated.odd_full (eq : N=4*(p^a*q^b)) (h : Primes p q)
    (sp : Spectral A B) (s : Saturated A B (twisted (shearPhase e)) R T)
    (odd : R.card%2=1) (hu : u ∈ T) (hv : v ∈ B)
    (rp : ∀ x ∈ R, ∀ z ∈ R, Same p i x z)
    (rq : ∀ x ∈ R, ∀ z ∈ R, Same q j x z)
    (cp : Same p (a-i) v u) (cq : Same q (b-j) v u) : v ∈ T := by
  by_contra no
  have z := s.outside (deformed sp eq e) hu hv no
  have even := sign_even (sign_on_grid eq h e s.nr
    (u:=v) (v:=u) (fun x hx y hy =>
      ⟨(rp _ hx _ hy).product cp (by omega),(rq _ hx _ hy).product cq (by omega)⟩)) z
  omega

end OrderFour.Rect
