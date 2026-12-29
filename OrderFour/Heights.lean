import OrderFour.Divisible
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {N p q a b : ℕ} {B : Finset (ZMod N)}

variable [NeZero N] {d : ZMod N} {c : ℕ}

variable {e w : ZMod N}

omit [NeZero N] in
theorem depth (hp : p.Prime) (eq : N=p^a*c) (z : ZMod N) :
    ∃ j ≤ a, addOrderOf (c • z) = p^j := by
  apply (Nat.dvd_prime_pow hp).mp
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,← eq,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem acts : c • (w*d)=w.val • (c • d) := by
  simp only [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_left_comm]

theorem transfer_zero (same : addOrderOf (c • d)=addOrderOf (c • e))
    (kill : c • (w*d)=0) : c • (w*e)=0 := by
  rwa [acts,← addOrderOf_dvd_iff_nsmul_eq_zero,same,addOrderOf_dvd_iff_nsmul_eq_zero,← acts] at kill

/-- A strict drop in primary order kills a step of prime order. -/
theorem drop_step (hp : p.Prime) (eq : N=p^a*c)
    (less : addOrderOf (c • e) < addOrderOf (c • d))
    (step : addOrderOf (w*d)=p) : c • (w*e)=0 := by
  obtain ⟨i,_,hi⟩ := depth hp eq e
  obtain ⟨j,_,hj⟩ := depth hp eq d
  rw [hi,hj] at less
  have lt : i<j := lt_of_not_ge fun ge => less.not_ge (Nat.pow_le_pow_right hp.pos ge)
  have k : (p*w.val) • (c • d)=0 := by
    rw [mul_smul,← acts,smul_comm,← step,addOrderOf_nsmul_eq_zero,smul_zero]
  have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr k
  rw [hj] at dv
  have dv' := (pow_dvd_pow p (show i+1 ≤ j from lt)).trans dv
  rw [pow_succ',Nat.mul_dvd_mul_iff_left hp.pos] at dv'
  rwa [acts,← addOrderOf_dvd_iff_nsmul_eq_zero,hi]

omit [NeZero N] in
theorem not_killed (hp : p.Prime) (cp : Nat.Coprime p c)
    (step : addOrderOf w=p) : c • w≠0 := by
  rw [Ne,← addOrderOf_dvd_iff_nsmul_eq_zero,step]
  exact hp.coprime_iff_not_dvd.mp cp

omit [NeZero N] in
theorem killed (dv : p ∣ c) (step : addOrderOf w=p) : c • w=0 := by
  rwa [← addOrderOf_dvd_iff_nsmul_eq_zero,step]

theorem same_height (hp : p.Prime) (eq : N=p^a*c) (cp : Nat.Coprime p c)
    (one : addOrderOf (w*d)=p) (two : addOrderOf (w*e)=p) :
    addOrderOf (c • d)=addOrderOf (c • e) :=
  le_antisymm (le_of_not_gt fun gt => not_killed hp cp two (drop_step hp eq gt one))
    (le_of_not_gt fun gt => not_killed hp cp one (drop_step hp eq gt two))

omit [NeZero N] in
theorem intersect_cycle {S T : Finset (ZMod N)} (bs : S ⊆ B) (bt : T ⊆ B)
    (s : RingSet q S d) (t : RingSet q T e)
    (small : B.card+1 < 2*q) :
    ∃ w, addOrderOf (w*d)=q ∧ addOrderOf (w*e)=q := by
  have a := card_union_add_card_inter S T
  have b := card_le_card (union_subset bs bt)
  rw [s.size,t.size] at a
  have big : 1 < (S ∩ T).card := by omega
  obtain ⟨x,hx,z,hz,ne⟩ := Finset.one_lt_card.mp big
  obtain ⟨xs,xt⟩ := mem_inter.mp hx
  obtain ⟨zs,zt⟩ := mem_inter.mp hz
  exact ⟨x-z,s.order _ xs _ zs ne,t.order _ xt _ zt ne⟩

end OrderFour.Small
