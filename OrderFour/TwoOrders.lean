import OrderFour.WholePattern
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

omit [NeZero q] in
theorem digit_order (hp : p.Prime) (eq : N=p^a*M)
    (l : Same p j.rev.val x z) (ne : digitsOf π x j.rev.val ≠ digitsOf π z j.rev.val) :
    addOrderOf (M • (x-z))=p^(j.val+1) := by
  have dv : p^a ∣ N := eq.symm ▸ Nat.dvd_mul_right _ _
  rw [cofactor_order eq π,map_sub]
  have upper : addOrderOf (π x-π z) ∣ p^(j.val+1) := by
    apply (order_mod _ _ (k:=j.rev.val) (by rw [Fin.val_rev];omega)).mpr
    apply seq_mod
    exact common_prefix π dv j.rev.isLt.le l
  obtain ⟨m,le,ord⟩ := (Nat.dvd_prime_pow hp).mp upper
  by_cases e : m=j.val+1
  · rw [ord,e]
  have low : addOrderOf (π x-π z) ∣ p^j.val := by rw [ord];exact pow_dvd_pow p (by omega)
  have rel := (order_mod _ _ (k:=j.rev.val+1) (by rw [Fin.val_rev];omega)).mp low
  exact (ne (List.cons.inj (from_mod rel)).1).elim

theorem two_orders (hp : p.Prime) (hq : q.Prime) (cop : Nat.Coprime p q)
    (eq : N=4*(p^a*q^b)) (l : Same p j.rev.val x z) (r : Same q k.rev.val x z)
    (left : digitsOf π x j.rev.val≠digitsOf π z j.rev.val)
    (right : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val) :
    addOrderOf (4 • (x-z))=p^(j.val+1)*q^(k.val+1) := by
  apply Nat.dvd_antisymm
  · have pair : (↑(p^j.rev.val*q^k.rev.val):ZMod N) ∣ x-z := by
      rw [Nat.cast_mul]
      apply ((cop.pow j.rev.val k.rev.val).cast (R:=ZMod N)).mul_dvd
      · rw [Nat.cast_pow];exact l
      · rw [Nat.cast_pow];exact r
    obtain ⟨m,hm⟩ := pair
    have ee : p^(j.val+1)*q^(k.val+1)*4*(p^j.rev.val*q^k.rev.val)=N := by
      calc
        _ = 4*(p^(j.val+1+j.rev.val)*q^(k.val+1+k.rev.val)) := by
          rw [pow_add p (j.val+1),pow_add q (k.val+1)];ring
        _ = N := by
          rw [show j.val+1+j.rev.val=a by rw [Fin.val_rev];omega,
            show k.val+1+k.rev.val=b by rw [Fin.val_rev];omega,← eq]
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,hm,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul,
      ee,ZMod.natCast_self,zero_mul]
  · have lp := digit_order (M:=q^b*4) hp (by rw [eq];ring) l left
    have rq := digit_order (M:=p^a*4) hq (by rw [eq];ring) r right
    rw [mul_smul] at lp rq
    rw [← lp,← rq]
    have c := cop.pow (j.val+1) (k.val+1)
    rw [← lp,← rq] at c
    apply c.mul_dvd_of_dvd_of_dvd <;>
      rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_comm,addOrderOf_nsmul_eq_zero,smul_zero]

omit [NeZero N] [NeZero p] [NeZero q] in
theorem cross_pair {X R S : Type*} {U : Finset X} (r : X → R) (c : X → S)
    (x z y w : X) (hx : x ∈ U) (hz : z ∈ U) (hy : y ∈ U) (hw : w ∈ U)
    (left : r x≠r z) (right : c y≠c w) :
    ∃ u ∈ U, ∃ v ∈ U, r u≠r v ∧ c u≠c v := by
  by_contra! fail
  have common (u) (hu : u ∈ U) : c u=c x := by
    by_cases h : r x=r u
    · exact (fail z hz u hu (fun e => left (h.trans e.symm))).symm.trans (fail x hx z hz left).symm
    · exact (fail x hx u hu h).symm
  exact right ((common y hy).trans (common w hw).symm)

end OrderFour.Advance
