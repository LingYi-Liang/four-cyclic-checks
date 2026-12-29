import OrderFour.CycleSet
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {N p q a b : ℕ} {B : Finset (ZMod N)}

variable [NeZero N] {d : ZMod N} {c : ℕ}

omit [NeZero N] in
theorem Complete.mono {U : Finset (ZMod N)} (h : Complete p a U d) (sub : U ⊆ B) :
    Complete p a B d := by
  obtain ⟨i,r,y,m,t⟩ := h
  exact ⟨i,r,y,fun k => sub (m k),t⟩

theorem under_twice (h : Primes p q) (ha : 0<a) (hb : 0<b) (eq : N=4*p^a*q^b)
    (z : mask B d=0) (even : 2 ∣ B.card) (small : B.card < 2*q) :
    mask B ((p^a*q^b) • d)=0 ∨ Complete p a B ((4*q^b) • d) := by
  by_cases has : Cycle q B d
  case neg => exact bin_or_full h ha hb eq z has
  have dv : q ∣ N := by rw [eq];exact dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
  obtain ⟨U,sub,ring,hz⟩ := has.extract h.right dv z
  have size := ring.size
  have le := card_le_card sub
  have n := card_sdiff_of_subset sub
  have odd := Nat.coprime_two_left.mp h.cq
  rw [Nat.odd_iff] at odd
  have ne : (B \ U).Nonempty := card_pos.mp (by omega)
  rcases axis_alternative h ha hb eq hz with bin|m|⟨_,_,m⟩
  · have := bin_even (eq.trans (Nat.mul_assoc _ _ _)) ne bin
    omega
  · exact Or.inr (m.mono sdiff_subset)
  · have := m.bound;omega

theorem odd_period {N : ℕ} [NeZero N] (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (eq : N=4*p^a*q^b) {C : Finset (ZMod N)} {d : ZMod N}
    (zero : mask C d=0) (size : C.card<q)
    (k : (p^a*q^b) • d=0) : differences [↑(N/p)] (tally C d)=0 := by
  have no : ¬Complete q b C ((4*p^a) • d) := by
    rintro ⟨_,_,m⟩;exact size.not_ge m.bound
  have d2 : 2 ∣ N := by rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have pd : p ∣ p^a*q^b := dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have dp : p ∣ N := by rw [eq,Nat.mul_assoc];exact dvd_mul_of_dvd_right pd _
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  have ns : (p^a*q^b) • (↑(N/2):ZMod N)≠0 := by
    intro e
    have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr e
    rw [step_order Nat.prime_two d2] at dv
    rw [Nat.odd_iff] at odd
    omega
  refine unsigned k (vanishing_step h.left dp pd) ns ?_
  intro x
  simpa only [one_smul] using per_p h ha hb eq zero no x ⟨1,h.left.one_lt⟩


theorem pure_divides (hp : p.Prime) (eq : N=p^a*c) (ne : B.Nonempty)
    (zero : mask B (c • d)=0) : p ∣ B.card := by
  have dv : addOrderOf (c • d) ∣ p^a := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,← eq,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  obtain ⟨j,le,ord⟩ := (Nat.dvd_prime_pow hp).mp dv
  cases j with
  | zero =>
    have e : c • d=0 := by
      have t := addOrderOf_nsmul_eq_zero (c • d)
      rwa [ord,pow_zero,one_smul] at t
    have nz : (B.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ne).ne'
    exact (nz (by simpa only [e,mask,mul_zero,AddChar.map_zero_eq_one,sum_const,nsmul_eq_mul,
      mul_one] using zero)).elim
  | succ j =>
    have hit : (⟨j,le⟩ : Fin a) ∈ positions p a B := by
      rw [mem_iff,← show addOrderOf (c • d)=p^((⟨j,le⟩ : Fin a).val+1) from ord]
      exact (at_order _ _).mp zero
    have v := card_pos.mpr (show (positions p a B).Nonempty from ⟨_,hit⟩)
    exact (dvd_pow_self _ v.ne').trans (divides hp a B)

theorem no_residual (h : Primes p q) (ha : 0<a) (hb : 0<b) (eq : N=4*p^a*q^b)
    (z : mask B d=0) (even : 2 ∣ B.card) (small : B.card < 2*q) (dvd : p ∣ B.card)
    (k : (p^a*q^b) • d=0) : ¬Cycle q B d := by
  intro full
  have dv : q ∣ N := by rw [eq];exact dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
  obtain ⟨U,size,hz⟩ := full.remove h.right dv z
  have odd := Nat.coprime_two_left.mp h.cq
  rw [Nat.odd_iff] at odd
  have ne : U.Nonempty := card_pos.mp (by omega)
  have zp := erase_binary h ha hb eq hz (by
    rintro ⟨_,_,m⟩;have := m.bound;omega) k
  have pu := pure_divides (a:=a) h.left (by rw [eq];ring) ne zp
  rw [← size,Nat.dvd_add_right pu] at dvd
  exact h.left.coprime_iff_not_dvd.mp h.pq dvd

end OrderFour.Small
