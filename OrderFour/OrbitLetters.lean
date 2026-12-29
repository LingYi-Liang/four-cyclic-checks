import OrderFour.Palette
import OrderFour.InteriorWeights
import OrderFour.CompleteAxis
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable [NeZero p] {π : ZMod N →+* ZMod (p^a)} {j : Fin a}

variable {n c : ℕ} [NeZero n] {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N}
variable {i : ι} {L : ZMod n}

omit [NeZero p] [NeZero N] in
theorem orbit_ne (hp : p.Prime) (dv : p ∣ n) (L : ZMod n) :
    Function.Injective (fun k : Fin p => L+k.val • (↑(n/p) : ZMod n)) := by
  intro u v eq
  dsimp only at eq
  rw [add_right_inj,nsmul_eq_nsmul_iff_modEq,Small.step_order hp dv] at eq
  exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] using eq)

omit [NeZero p] [NeZero N] in
theorem orbit_low (dv : c ∣ n/p) (dn : p ∣ n) (i : Fin p)
    (occ : (x.val:ZMod n)=L+i.val • (↑(n/p):ZMod n)) :
    x.val ≡ L.val [MOD c] := by
  have div : c ∣ n := dv.trans (Nat.div_dvd_of_dvd dn)
  have eq : (x.val:ZMod n)=↑(L.val + i.val*(n/p)) := by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,occ,nsmul_eq_mul]
  have t := ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).of_dvd div
  obtain ⟨k,hk⟩ := dv
  refine t.trans ?_
  rw [hk,mul_left_comm i.val,add_comm]
  exact Nat.ModEq.modulus_mul_add

theorem assign (hp : p.Prime) (π : ZMod N →+* ZMod (p^a))
    (j : Fin a) (sz : n=p^(j.val+1)*c) (co : Nat.Coprime p c)
    (L : ZMod n) (y : Fin p → ZMod N) (occ : ∀ i, ((y i).val:ZMod n)=L+i.val • (↑(n/p):ZMod n)) :
    Function.Bijective (fun i => digitsOf π (y i) j.val) := by
  have pn : p ∣ n := by rw [sz];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have div : n/p=p^j.val*c := by rw [sz,pow_succ',mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  have v : p^j.val ∣ n/p := by rw [div];exact Nat.dvd_mul_right _ _
  have z : c ∣ n/p := by rw [div];exact Nat.dvd_mul_left _ _
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro i k eq
  have lo := (orbit_low v pn i (occ i)).trans (orbit_low v pn k (occ k)).symm
  have pref := from_mod (((cast_residue π _ j.isLt.le (y i)).symm.trans lo).trans
    (cast_residue π _ j.isLt.le (y k)))
  have e := equal_address π j pref eq
  rw [addr,addr,ZMod.natCast_eq_natCast_iff] at e
  have r := (orbit_low z pn i (occ i)).trans (orbit_low z pn k (occ k)).symm
  apply orbit_ne hp pn L
  dsimp only
  rw [← occ,← occ,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd,sz,Nat.cast_mul]
  exact ((co.pow_left (j.val+1)).cast (R:=ℤ)).mul_dvd e.dvd r.dvd

end OrderFour.Advance
