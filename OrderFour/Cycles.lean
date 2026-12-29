import OrderFour.Small
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {N p q a b : ℕ} {B : Finset (ZMod N)}

variable [NeZero N] {d : ZMod N} {c : ℕ}

/-- A full cycle in the actual character values. This is stronger
than a full digit in just one of the projections. -/
def Cycle (q : ℕ) (B : Finset (ZMod N)) (d : ZMod N) :=
  ∃ x, ∀ i : Fin q, ∃ y ∈ B, y*d=x+i.val • (↑(N/q):ZMod N)

theorem Cycle.remove (hq : q.Prime) (dv : q ∣ N) (z : mask B d=0)
    (orbit : Cycle q B d) : ∃ U : Finset (ZMod N), U.card+q=B.card ∧ mask U d=0 := by
  obtain ⟨x,all⟩ := orbit
  choose y mem hy using all
  let t := (↑(N/q) : ZMod N)
  have ord := step_order hq dv
  have inj : Function.Injective y := by
    intro i j eq
    have e := (hy i).symm.trans ((congrArg (· * d) eq).trans (hy j))
    rw [add_right_inj,nsmul_eq_nsmul_iff_modEq,ord] at e
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using e)
  let U := univ.image y
  have sub : U ⊆ B := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact mem i
  have size : U.card=q := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have pr : IsPrimitiveRoot (ZMod.stdAddChar t) q := by
    have e := primitiveChar t
    rwa [show addOrderOf t=q from ord] at e
  have vanish : mask U d=0 := by
    rw [mask,sum_image inj.injOn]
    simp_rw [hy,AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow]
    rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun i => (ZMod.stdAddChar t)^i),
        pr.geom_sum_eq_zero hq.one_lt,mul_zero]
  refine ⟨B \ U,?_,?_⟩
  · have := card_le_card sub
    rw [card_sdiff_of_subset sub];omega
  · unfold mask at *
    rw [sum_sdiff_eq_sub sub,z,vanish,sub_zero]

theorem bin_even {k : ℕ} (eq : N=4*k) (ne : B.Nonempty) (z : mask B (k • d)=0) :
    2 ∣ B.card := by
  have dv : addOrderOf (k • d) ∣ 2^2 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,show (2:ℕ)^2=4 by decide,
      ← eq,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  obtain ⟨j,le,ord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  cases j with
  | zero =>
    have e : k • d=0 := by
      have t := addOrderOf_nsmul_eq_zero (k • d)
      rwa [ord,pow_zero,one_smul] at t
    have nz : (B.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ne).ne'
    exact (nz (by simpa only [e,mask,mul_zero,AddChar.map_zero_eq_one,sum_const,nsmul_eq_mul,
      mul_one] using z)).elim
  | succ j =>
    have hit : (⟨j,le⟩ : Fin 2) ∈ positions 2 2 B := by
      rw [mem_iff,← show addOrderOf (k • d)=2^((⟨j,le⟩ : Fin 2).val+1) from ord]
      exact (at_order _ _).mp z
    have v := card_pos.mpr (show (positions 2 2 B).Nonempty from ⟨_,hit⟩)
    exact (dvd_pow_self _ v.ne').trans (divides Nat.prime_two 2 B)

theorem no_cycle (h : Primes p q) (ha : 0<a) (hb : 0<b) (eq : N=4*p^a*q^b)
    (z : mask B d=0) (even : 2 ∣ B.card) (small : B.card < p+q) : ¬Cycle q B d := by
  intro full
  have dv : q ∣ N := by rw [eq];exact dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
  obtain ⟨U,size,hz⟩ := full.remove h.right dv z
  have odd := Nat.coprime_two_left.mp h.cq
  rw [Nat.odd_iff] at odd
  have ne : U.Nonempty := card_pos.mp (by omega)
  have pq := h.lt
  rcases axis_alternative h ha hb eq hz with bin|⟨_,_,m⟩|⟨_,_,m⟩
  · have := bin_even (eq.trans (Nat.mul_assoc _ _ _)) ne bin
    omega
  · have := m.bound;omega
  · have := m.bound;omega

end OrderFour.Small
