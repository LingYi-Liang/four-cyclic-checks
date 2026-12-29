import OrderFour.LineSigns
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable [NeZero p] {π : ZMod N →+* ZMod (p^a)} {j : Fin a}

def addr (p i : ℕ) (x : ZMod N) : ZMod (p^(i+1)) := ↑x.val
def target (p i : ℕ) (x : ZMod N) (k : Fin p) : ZMod (p^(i+1)) :=
  ↑(x.val%p^i+p^i*k.val)

omit [NeZero N] in
theorem accessible (p i : ℕ) [NeZero p] (x : ZMod N) (k : Fin p) :
    ∃ n : ℕ, target p i x k = addr p i x + n • (↑(p^i : ℕ) : ZMod (p^(i+1))) := by
  let v := x.val/p^i
  have le : v ≤ p*v+k.val := le_trans (Nat.le_mul_of_pos_left _ (NeZero.pos p)) (by omega)
  refine ⟨p*v+k.val-v,?_⟩
  have eq : x.val + (p*v+k.val-v)*p^i = x.val%p^i+p^i*k.val + p^(i+1)*v := by
    have h : x.val=x.val%p^i+p^i*v := (Nat.mod_add_div _ _).symm
    have e := congrArg (fun t : ℕ => p^i*t) (Nat.sub_add_cancel le)
    rw [pow_succ]
    linarith
  rw [addr,nsmul_eq_mul,← Nat.cast_mul,← Nat.cast_add,eq,Nat.cast_add,
    Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
  rfl

omit [NeZero N] in
theorem from_mod {u v : ZMod (p^a)} {i : ℕ} (e : u.val ≡ v.val [MOD p^i]) :
    prefixOf (seq u) i=prefixOf (seq v) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have f := e.of_dvd (pow_dvd_pow p (Nat.le_succ i))
    rw [prefixOf,prefixOf,ih f]
    congr 1
    apply Fin.ext
    change u.val/p^i%p=v.val/p^i%p
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,← pow_succ]
    rw [show u.val%p^(i+1)=v.val%p^(i+1) from e]

theorem cast_residue (π : ZMod N →+* ZMod (p^a)) (i : ℕ) (bound : i≤a) (x : ZMod N) :
    x.val ≡ (π x).val [MOD p^i] := by
  apply Nat.ModEq.of_dvd (pow_dvd_pow p bound)
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,← map_natCast π,ZMod.natCast_zmod_val]

theorem address (π : ZMod N →+* ZMod (p^a)) (j : Fin a) (x y : ZMod N) (k : Fin p)
    (eq : addr p j.val y=target p j.val x k) :
    prefixOf (digitsOf π y) j.val=prefixOf (digitsOf π x) j.val ∧
    digitsOf π y j.val=k := by
  have below := Nat.mod_lt x.val (pow_pos (NeZero.pos p) j.val)
  have upper : x.val%p^j.val+p^j.val*k.val < p^(j.val+1) := by
    have h := Nat.mul_le_mul_left (p^j.val) k.isLt
    rw [Nat.mul_succ] at h
    rw [pow_succ];omega
  rw [addr,target,ZMod.natCast_eq_natCast_iff] at eq
  have f := (cast_residue π (j.val+1) j.isLt y).symm.trans eq
  constructor
  · apply from_mod
    refine ((f.of_dvd (pow_dvd_pow p (Nat.le_succ j.val))).trans ?_).trans
      (cast_residue π _ j.isLt.le x)
    rw [Nat.add_comm]
    exact Nat.ModEq.modulus_mul_add.trans (by simp [Nat.ModEq])
  · apply Fin.ext
    change (π y).val / p^j.val % p = k.val
    have e : (π y).val%p^(j.val+1)=x.val%p^j.val+p^j.val*k.val :=
      Eq.trans f (Nat.mod_eq_of_lt upper)
    rw [← Nat.mod_mul_right_div_self,← pow_succ,e]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm k.val];exact Nat.le_add_left _ _
    · rw [Nat.succ_mul,Nat.mul_comm k.val];omega

end OrderFour.Advance
