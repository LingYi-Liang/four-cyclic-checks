import OrderFour.Cycles
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {N p q a b : ℕ} {B : Finset (ZMod N)}

variable [NeZero N] {d : ZMod N} {c : ℕ}

theorem per_q (h : Primes p q) (ha : 0<a) (hb : 0<b) (eq : N=4*p^a*q^b)
    (zero : mask B d=0) (no : ¬ Complete p a B ((4*q^b) • d))
    (x : ZMod N) (i : Fin q) :
    diff (↑(N/2)) (tally B d) x =
      diff (↑(N/2)) (tally B d) (x+i.val • (↑(N/q):ZMod N)) := by
  have d2 : 2 ∣ 4*q^b := dvd_mul_of_dvd_left (by decide) _
  have dq : q ∣ 4*q^b := dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
  have pe : N=p^a*(4*q^b) := by rw [eq];ring
  have ks := vanishing_step Nat.prime_two
    (by rw [pe];exact dvd_mul_of_dvd_right d2 _ : 2 ∣ N) d2
  have kt := vanishing_step h.right
    (by rw [pe];exact dvd_mul_of_dvd_right dq _ : q ∣ N) dq
  have cop : Nat.Coprime p (4*q^b) := (h.cp.symm.pow_right 2).mul_right (h.pq.pow_right b)
  obtain ⟨j,miss⟩ := omit_axis h.left pe ha cop ks kt no x
  let u : Fin p := ⟨0,h.left.pos⟩
  let v : Fin q := ⟨0,h.right.pos⟩
  have om (k : Fin q) : signedTable p q B d x j k=0 := miss _
  have e := signed_additive h ha hb eq zero x u j v i
  rw [om,om,add_zero,add_zero] at e
  simpa only [signedTable,orbit,u,v,zero_smul,add_zero] using e

theorem bin_or_full (h : Primes p q) (ha : 0<a) (hb : 0<b) (eq : N=4*p^a*q^b)
    (zero : mask B d=0) (short : ¬ Cycle q B d) :
    mask B ((p^a*q^b) • d)=0 ∨ Complete p a B ((4*q^b) • d) := by
  by_contra! bad
  obtain ⟨non,abs⟩ := bad
  have d2 : 2 ∣ N := by rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  obtain ⟨w,ne⟩ := unless_binary odd d2 non
  have same := per_q h ha hb eq zero abs w
  unfold diff tally at same ne
  apply short
  rcases lt_or_gt_of_ne ne with lt|gt
  · refine ⟨w+↑(N/2),fun i => witness ?_⟩
    rw [add_right_comm]
    have := same i
    unfold tally
    omega
  · refine ⟨w,fun i => witness ?_⟩
    have := same i
    unfold tally
    omega

omit [NeZero N] in
theorem off {w : ZMod N} (k : c • d=0) (ne : c • w ≠ 0) : tally B d w =0 := by
  by_contra bad
  obtain ⟨y,_,rfl⟩ := witness bad
  exact ne (by rw [nsmul_eq_mul,mul_left_comm,← nsmul_eq_mul c,k,mul_zero])

theorem mono_p (h : Primes p q) (ha : 0<a) (hb : 0<b) (eq : N=4*p^a*q^b)
    (zero : mask B d=0) (short : ¬ Cycle q B d)
    (k : (p^a*q^b) • d=0) : mask B ((4*q^b) • d)=0 := by
  let c := p^a*q^b
  let s := (↑(N/2) : ZMod N)
  let t := (↑(N/p) : ZMod N)
  let w := (↑(N/q) : ZMod N)
  have d2 : 2 ∣ N := by rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have pd : p ∣ c := dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have qd : q ∣ c := dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
  have dp : p ∣ N := by rw [eq,Nat.mul_assoc];exact dvd_mul_of_dvd_right pd _
  have dq : q ∣ N := by rw [eq,Nat.mul_assoc];exact dvd_mul_of_dvd_right qd _
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  have ns : c • s≠0 := by
    intro e
    have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr e
    rw [show addOrderOf s=2 from step_order Nat.prime_two d2] at dv
    rw [Nat.odd_iff] at odd
    unfold c at dv
    omega
  have kt : c • t=0 := vanishing_step h.left dp pd
  have kw : c • w=0 := vanishing_step h.right dq qd
  have cp : Nat.Coprime p (4*q^b) := (h.cp.symm.pow_right 2).mul_right (h.pq.pow_right b)
  apply from_period cp h.left (step_order h.left dp)
  funext x
  change tally B d x-tally B d (x+t)=0
  by_cases kx : c • x=0
  case neg =>
    rw [off k kx,off k (show c • (x+t)≠0 by rw [smul_add,kt,add_zero];exact kx),sub_zero]
  have plain (i : Fin p) (j : Fin q) : signedTable p q B d x i j =
      tally B d (x+i.val • t+j.val • w) := by
    have ne : c • (x+i.val • t+j.val • w+s)≠0 := by
      rw [smul_add,smul_add,smul_add,kx,smul_comm c i.val,kt,smul_zero,smul_comm c j.val,
        kw,smul_zero,zero_add,zero_add,zero_add]
      exact ns
    exact sub_eq_self.mpr (off k ne)
  let u : Fin p := ⟨0,h.left.pos⟩
  let v : Fin q := ⟨0,h.right.pos⟩
  let r : Fin p := ⟨1,h.left.one_lt⟩
  have rel (j : Fin q) : tally B d x + tally B d (x+t+j.val • w) =
      tally B d (x+j.val • w) + tally B d (x+t) := by
    have e := signed_additive h ha hb eq zero x u r v j
    simp only [plain,u,v,r,one_smul,zero_smul,add_zero] at e
    exact e
  apply sub_eq_zero.mpr
  by_contra ne
  apply short
  rcases lt_or_gt_of_ne ne with lt|gt
  · refine ⟨x+t,fun j => witness ?_⟩
    have z := rel j
    change tally B d (x+t+j.val • w) ≠ 0
    unfold tally at lt z ⊢
    omega
  · refine ⟨x,fun j => witness ?_⟩
    have z := rel j
    change tally B d (x+j.val • w) ≠ 0
    unfold tally at gt z ⊢
    omega

end OrderFour.Small
