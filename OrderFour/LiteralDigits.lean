import OrderFour.Literal
set_option autoImplicit false
noncomputable section
namespace OrderFour.Statement
open Finset Tiling
open scoped Classical
variable {N p q a b d : ℕ} {X Y : Finset (ZMod N)}


variable [NeZero N] [NeZero p]
variable (π : ZMod N →+* ZMod (p^d))

theorem lower_digits (x : ZMod N) (r) (le : r≤d) :
    (π x).val % p^r=x.val % p^r := by
  have e : (π x).val ≡ x.val [MOD p^d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by rw [ZMod.natCast_zmod_val,← map_natCast π,ZMod.natCast_zmod_val])
  exact e.of_dvd (pow_dvd_pow _ le)

theorem actual_digit (x : ZMod N) (i : Fin d) :
    Digits.letter (π x) i=x.val / p^i.val % p := by
  have h := lower_digits π x _ (show i.val+1≤d from i.isLt)
  rw [pow_succ] at h
  rw [Digits.letter,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self _ _ _,h]

theorem difference_iff (X : Finset (ZMod N)) (x y : ZMod N) :
    Digits.Hit (Pure.positions p d X) (π x) (π y) ↔ differs p d X x y := by
  rw [differs,character_zeros]
  unfold Digits.Hit Nat.ModEq
  simp only [lower_digits π x _ (Fin.isLt _).le,lower_digits π y _ (Fin.isLt _).le,
    actual_digit,Subtype.exists,exists_prop]

theorem fixed_iff (Y : Finset (ZMod N)) (x : ZMod N) :
    (Digits.split p (Pure.flip (Pure.positions p d Y)) (π x)).1=0 ↔ fixed p d Y x := by
  rw [fixed,character_zeros]
  constructor
  · intro e i hi
    have k : i.rev ∈ Pure.flip (Pure.positions p d Y) := Pure.mem_flip.mpr (by rw [Fin.rev_rev];exact hi)
    have a := Digits.split_letter _ (π x) (⟨i.rev,k⟩:↥(Pure.flip (Pure.positions p d Y)))
    rw [e,actual_digit] at a
    change 0=x.val / p^i.rev.val % p at a
    rw [show d-1-i.val=i.rev.val by rw [Fin.val_rev];omega]
    exact a.symm
  intro h
  funext i
  apply Fin.ext
  rw [Digits.split_letter,actual_digit]
  have m := h i.val.rev (Pure.mem_flip.mp i.property)
  rw [show d-1-i.val.rev.val=i.val.val by rw [Fin.val_rev];omega] at m
  exact m

variable [NeZero q]
variable (h : Primes p q) {X Y : Finset (Cyclic p q a b)}

def binaryAxis (h : Primes p q) : Cyclic p q a b →+* ZMod (2^2) :=
  (RingHom.fst _ _).comp ((RingHom.fst _ _).comp (h.coords a b).toRingHom)

omit [NeZero N] in
theorem specified_digits (Y : Finset (Cyclic p q a b)) : digits p q a b Y=canonical h Y := by
  ext t
  rw [digits,mem_filter,and_iff_right (mem_univ _),canonical,complement,Digits.memZero,
    ← fixed_iff (binaryAxis h),← fixed_iff (Process.firstAxis h),← fixed_iff (Process.secondAxis h)]
  rw [Prod.ext_iff,Prod.ext_iff,and_assoc]
  rfl

omit [NeZero N] in
theorem own (m : Paper.SelfSeparated h X) : separated p q a b X := by
  intro x hx z hz ne
  rw [← difference_iff (binaryAxis h),← difference_iff (Process.firstAxis h),
    ← difference_iff (Process.secondAxis h)]
  exact m x hx z hz ne

end OrderFour.Statement
