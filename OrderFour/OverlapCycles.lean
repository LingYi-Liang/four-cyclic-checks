import OrderFour.Gap
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}


variable {d e : Cyclic p q a b} {U V S T : Finset (Cyclic p q a b)}

def phase {N : ℕ} (c : ℕ) (d x : ZMod N) := c • (x*d)

omit [NeZero p] [NeZero q] in
theorem phase_iff {N c : ℕ} {x y d : ZMod N} :
    phase c d x=phase c d y ↔ c • ((x-y)*d)=0 := by
  rw [sub_mul,smul_sub,sub_eq_zero]
  rfl

omit [NeZero p] [NeZero q] in
theorem RingSet.constant {N m c : ℕ} {U : Finset (ZMod N)} {d : ZMod N}
    (s : RingSet m U d) (dv : m ∣ c) {x z : ZMod N} (hx : x ∈ U) (hz : z ∈ U) :
    phase c d x=phase c d z := by
  by_cases e : x=z
  · rw [e]
  exact phase_iff.mpr (killed dv (s.order _ hx _ hz e))

omit [NeZero p] [NeZero q] in
theorem RingSet.separate {N m c : ℕ} {U : Finset (ZMod N)} {d : ZMod N}
    (s : RingSet m U d) (hp : m.Prime) (cop : Nat.Coprime m c) {x z : ZMod N}
    (hx : x ∈ U) (hz : z ∈ U) (ne : x≠z) : phase c d x ≠ phase c d z := by
  rw [Ne,phase_iff]
  exact not_killed hp cop (s.order _ hx _ hz ne)

variable (g : Gap A B)
include g

theorem Gap.cq : q.Coprime (4*p^a) :=
  (g.primes.cq.symm.pow_right 2).mul_right (g.primes.pq.symm.pow_right a)

theorem Gap.cp : p.Coprime (4*q^b) :=
  (g.primes.cp.symm.pow_right 2).mul_right (g.primes.pq.pow_right b)

theorem Gap.pdvd : p ∣ 4*p^a := dvd_mul_of_dvd_right (dvd_pow_self _ g.ha.ne') _

theorem Gap.qdvd : q ∣ 4*q^b := dvd_mul_of_dvd_right (dvd_pow_self _ g.hb.ne') _

theorem Gap.q_height (u : Plain A d) (v : Plain A e) :
    addOrderOf ((4*p^a) • d)=addOrderOf ((4*p^a) • e) := by
  obtain ⟨S,ss,r,_⟩ := g.long u
  obtain ⟨T,tt,t,_⟩ := g.long v
  have up := g.upper
  have even := g.two
  obtain ⟨w,wi,wj⟩ := intersect_cycle ss tt r t (by omega)
  exact same_height (a:=b) g.primes.right (mul_comm _ _) g.cq wi wj

theorem Gap.apart (u : Plain A d) (v : Plain B e) : (4*p^a) • (e*d) ≠ 0 := by
  obtain ⟨S,sub,s,_⟩ := g.long u
  obtain ⟨x,hx,z,hz,ne,c⟩ := colour_collision S (by rw [s.size];exact g.letters)
  have t : Plain B (x-z) := ⟨x,sub hx,z,sub hz,ne,c,rfl⟩
  intro fail
  rw [mul_comm e d] at fail
  have out := transfer_zero (g.swap.q_height v t) fail
  rw [mul_comm d (x-z)] at out
  exact not_killed g.primes.right g.cq (s.order _ hx _ hz ne) out

theorem Gap.max_four (u : Plain A d) (sub : U ⊆ B)
    (constant : ∀ x ∈ U, ∀ z ∈ U, phase (4*p^a) d x=phase (4*p^a) d z) :
    U.card ≤ 4 := by
  by_contra! over
  obtain ⟨x,hx,z,hz,ne,c⟩ := colour_collision U over
  exact g.apart u (show Plain B (x-z) from ⟨x,sub hx,z,sub hz,ne,c,rfl⟩)
    (phase_iff.mp (constant x hx z hz))

theorem Gap.three : p=3 := by
  obtain ⟨_,d⟩ := g.has
  obtain ⟨_,_,_,T,sub,t⟩ := g.both d
  have le := g.max_four d sub (fun _ hx _ hz => t.constant g.pdvd hx hz)
  rw [t.size] at le
  have odd := Nat.coprime_two_left.mp g.primes.cp
  rw [Nat.odd_iff] at odd
  have := g.primes.odd
  omega

end OrderFour.Small
