import OrderFour.SignedProjection
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {N p q a b : ℕ} {B : Finset (ZMod N)}

variable [NeZero N] {d : ZMod N} {c : ℕ}

theorem per_p (h : Primes p q) (ha : 0<a) (hb : 0<b) (eq : N=4*p^a*q^b)
    (zero : mask B d=0) (no : ¬ Complete q b B ((4*p^a) • d))
    (x : ZMod N) (i : Fin p) :
    diff (↑(N/2)) (tally B d) x =
      diff (↑(N/2)) (tally B d) (x+i.val • (↑(N/p):ZMod N)) := by
  have d2 : 2 ∣ 4*p^a := dvd_mul_of_dvd_left (by decide) _
  have dp : p ∣ 4*p^a := dvd_mul_of_dvd_right (dvd_pow_self _ ha.ne') _
  have ks := vanishing_step Nat.prime_two
    (by rw [eq];exact dvd_mul_of_dvd_left d2 _ : 2 ∣ N) d2
  have kt := vanishing_step h.left
    (by rw [eq];exact dvd_mul_of_dvd_left dp _ : p ∣ N) dp
  have cop : Nat.Coprime q (4*p^a) := (h.cq.symm.pow_right 2).mul_right (h.pq.symm.pow_right a)
  obtain ⟨j,miss⟩ := omit_axis h.right (eq.trans (mul_comm _ _)) hb cop ks kt no x
  let u : Fin p := ⟨0,h.left.pos⟩
  let v : Fin q := ⟨0,h.right.pos⟩
  have om (k : Fin p) : signedTable p q B d x k j=0 := by
    unfold signedTable orbit
    rw [add_right_comm]
    exact miss _
  have e := signed_additive h ha hb eq zero x u i v j
  rw [om,om,add_zero,zero_add] at e
  simpa only [signedTable,orbit,u,v,zero_smul,add_zero] using e

theorem axis_alternative (h : Primes p q) (ha : 0<a) (hb : 0<b) (eq : N=4*p^a*q^b)
    (zero : mask B d=0) :
    mask B ((p^a*q^b) • d)=0 ∨ Complete p a B ((4*q^b) • d) ∨
      Complete q b B ((4*p^a) • d) := by
  by_cases bin : mask B ((p^a*q^b) • d)=0
  · exact Or.inl bin
  by_cases no : Complete q b B ((4*p^a) • d)
  · exact Or.inr (Or.inr no)
  have d2 : 2 ∣ N := by rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have dp : p ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ ha.ne') _) _
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  obtain ⟨w,ne⟩ := unless_binary odd d2 bin
  have ks := vanishing_step Nat.prime_two d2
    (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) (q^b))
  have cp : Nat.Coprime p (4*q^b) := (h.cp.symm.pow_right 2).mul_right (h.pq.pow_right b)
  right;left
  apply projected h.left (by rw [eq];ring) cp (step_order h.left dp) w
  intro i
  have nz := per_p h ha hb eq zero no w i
  apply see (x:=w) (t:=i.val • (↑(N/p):ZMod N)) (u:=0) ks (smul_zero _)
  rw [add_zero,← nz]
  exact ne

omit [NeZero N] in
theorem unsigned {s t : ZMod N} (kd : c • d=0) (kt : c • t=0) (ns : c • s≠0)
    (h : ∀ x, diff s (tally B d) x=diff s (tally B d) (x+t)) :
    differences [t] (tally B d)=0 := by
  have van (w : ZMod N) (ne : c • w ≠ 0) : tally B d w=0 := by
    by_contra no
    obtain ⟨y,_,rfl⟩ := witness no
    exact ne (by rw [nsmul_eq_mul,mul_left_comm,← nsmul_eq_mul c,kd,mul_zero])
  funext x
  change tally B d x-tally B d (x+t)=0
  by_cases kx : c • x=0
  · have e := h x
    rw [diff,diff,van (x+s) (by rw [smul_add,kx,zero_add];exact ns),
      van (x+t+s) (by rw [smul_add,smul_add,kx,kt,zero_add,zero_add];exact ns)] at e
    exact sub_eq_zero.mpr (by simpa only [sub_zero] using e)
  rw [van x kx,van (x+t) (by rw [smul_add,kt,add_zero];exact kx),sub_zero]

theorem from_period {t : ZMod N} (cop : Nat.Coprime p c) (hp : p.Prime)
    (ord : addOrderOf t=p) (h : differences [t] (tally B d)=0) :
    mask B (c • d)=0 := by
  have z := (zero_differences [t] (tally B d) c).mp
    (by simp only [h,coeff,Pi.zero_apply,Int.cast_zero,zero_mul,sum_const_zero])
  rw [tally_local] at z
  refine z.resolve_right ?_
  rintro ⟨v,hv,hk⟩
  rw [List.mem_singleton.mp hv,mul_comm,← nsmul_eq_mul] at hk
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk
  rw [ord] at dvd
  exact hp.coprime_iff_not_dvd.mp cop dvd

end OrderFour.Small
