import OrderFour.RelativeSigns
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable [NeZero p] {π : ZMod N →+* ZMod (p^a)} {j : Fin a}

variable {ι : Type} [Fintype ι] {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N}
variable {i k : ι}

omit [NeZero p] in
theorem residue {i : ℕ} (dv : p^i ∣ N) (same : Same p i x z) :
    x.val ≡ z.val [MOD p^i] := by
  let c := ZMod.castHom dv (ZMod (p^i))
  obtain ⟨w,hw⟩ := same
  have t : c x-c z=0 := by
    rw [← map_sub,hw,map_mul,map_pow,map_natCast,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
  rw [← ZMod.natCast_eq_natCast_iff,← map_natCast c,← map_natCast c,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  exact sub_eq_zero.mp t

theorem common_prefix (π : ZMod N →+* ZMod (p^a)) {i : ℕ}
    (dv : p^a ∣ N) (le : i≤a) (same : Same p i x z) :
    prefixOf (digitsOf π x) i=prefixOf (digitsOf π z) i := by
  have m := residue ((pow_dvd_pow p le).trans dv) same
  exact from_mod (((cast_residue π _ le x).symm.trans m).trans (cast_residue π _ le z))

theorem detects (π : ZMod N →+* ZMod (p^a)) (j : Fin a)
    (dv : p^a ∣ N) (ne : digitsOf π x j.val≠digitsOf π z j.val)
    {k : ℕ} (same : Same p k x z) : k ≤ j.val := by
  by_contra! lt
  have e := common_prefix π dv j.isLt (same.before (show j.val+1≤k from lt))
  exact ne (List.cons.inj e).1

theorem single_order (π : ZMod N →+* ZMod (p^a)) (j : Fin a)
    (hp : p.Prime) (cop : Nat.Coprime p q)
    (eq : N=4*(p^a*q^b)) (l : Same p j.rev.val x z) (r : Same q b x z)
    (ne : digitsOf π x j.rev.val ≠ digitsOf π z j.rev.val) :
    addOrderOf (4 • (x-z))=p^(j.val+1) := by
  have fac : N=p^a*(4*q^b) := by rw [eq];ring
  have div : addOrderOf (4 • (x-z)) ∣ p^(j.val+1) := by
    have pair : (↑(p^j.rev.val*q^b):ZMod N) ∣ x-z := by
      rw [Nat.cast_mul]
      apply ((cop.pow j.rev.val b).cast (R:=ZMod N)).mul_dvd
      · rw [Nat.cast_pow]; exact l
      · rw [Nat.cast_pow]; exact r
    obtain ⟨m,hm⟩ := pair
    have ee : p^(j.val+1)*4*(p^j.rev.val*q^b)=N := by
      rw [eq,show p^(j.val+1)*4*(p^j.rev.val*q^b) = 4*((p^(j.val+1)*p^j.rev.val)*q^b)
        by ring,← pow_add,show j.val+1+j.rev.val=a by rw [Fin.val_rev];omega]
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,hm,nsmul_eq_mul,
        ← mul_assoc,← Nat.cast_mul,ee,ZMod.natCast_self,zero_mul]
  obtain ⟨k,hk,ord⟩ := (Nat.dvd_prime_pow hp).mp div
  by_cases high : k=j.val+1
  · rw [ord,high]
  have smaller : p^j.val • (4 • (x-z))=0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ord];exact pow_dvd_pow p (by omega))
  have zero : p^j.val • ((4*q^b) • (x-z))=0 := by
    rw [mul_smul,smul_comm 4 (q^b),smul_comm (p^j.val) (q^b),smaller,smul_zero]
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,cofactor_order fac π,map_sub] at zero
  have md := (order_mod _ _ (j:=j.val) (k:=j.rev.val+1) (by rw [Fin.val_rev];omega)).mp zero
  exact (ne (List.cons.inj (from_mod md)).1).elim

end OrderFour.Advance
