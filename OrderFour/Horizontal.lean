import OrderFour.Deformation
import OrderFour.Components

/- Separate the two binary digits from the odd character without
choosing CRT representatives. For N=4M with M odd, M^2 is the
idempotent selecting the 4-coordinate. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Rect
open Finset
variable {N M : ℕ} [NeZero N]

def horiz (M : ℕ) (x : ZMod N) := x - M^2 • x

def vertical (M : ℕ) (e : Bool) (x y : ZMod N) :=
  ZMod.stdAddChar (M^2 • (x*y)) * shearPhase e (lowBit x) (lowBit y)

theorem odd_kills (eq : N=4*M) (odd : Odd M) (x : ZMod N) : M • horiz M x = 0 := by
  let r := ZMod.castHom (show 4 ∣ N by rw [eq]; exact Nat.dvd_mul_right _ _) (ZMod 4)
  have e : ((M^2 : ℕ) : ZMod 4) = 1 := by
    have h := Nat.odd_iff.mp odd
    have v : M % 4 = 1 ∨ M % 4 = 3 := by omega
    rw [← Nat.cast_one (R:=ZMod 4), ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [pow_two,Nat.mul_mod]
    rcases v with l|l <;> rw [l]
  rw [cofactor_kernel eq r,horiz,map_sub,map_nsmul,nsmul_eq_mul,e,one_mul,sub_self]

omit [NeZero N] in
theorem four_horiz (eq : N=4*M) (x : ZMod N) : 4 • horiz M x = 4 • x := by
  have kill : N • x = 0 := by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rw [horiz,nsmul_sub,← mul_nsmul,show M^2*4=M*N by rw [eq];ring,
    mul_comm M N,mul_nsmul,kill,smul_zero,sub_zero]

theorem horiz_order (eq : N=4*M) (odd : Odd M) (x : ZMod N) :
    addOrderOf (horiz M x) = addOrderOf (4 • x) := by
  rw [← four_horiz eq]
  let y := horiz M x
  have d : addOrderOf y ∣ M := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (odd_kills eq odd x)
  have cop : Nat.Coprime (addOrderOf y) 4 :=
    Nat.Coprime.of_dvd_left d ((Nat.coprime_two_right.mpr odd).pow_right 2)
  apply Nat.dvd_antisymm
  · apply cop.dvd_of_dvd_mul_left
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,mul_nsmul,addOrderOf_nsmul_eq_zero]
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_comm,addOrderOf_nsmul_eq_zero,smul_zero]

theorem vertical_sign (eq : N=4*M) (odd : Odd M) (e : Bool) (x y : ZMod N) :
    vertical M e x y = 1 ∨ vertical M e x y = -1 := by
  have sq : ZMod.stdAddChar (M^2 • (x*y)) ^ 2 = (-1:ℂ)^(x*y).val := by
    rw [← AddChar.map_nsmul_eq_pow,← mul_nsmul,show M^2*2=2*M*M by ring,
      mul_nsmul,AddChar.map_nsmul_eq_pow,half_phase eq,pow_right_comm,odd.neg_one_pow]
  have ex : ((-1:ℂ)^(x*y).val) = (-1:ℂ)^(lowBit x * lowBit y) := by
    have u (n : ℕ) : (-1:ℂ)^n = (-1:ℂ)^(n%2) := by
      rw [← Nat.mod_add_div n 2,pow_add,pow_mul,neg_one_sq,one_pow,mul_one]
      simp [Nat.add_mod]
    rw [u (x*y).val,u (lowBit x*lowBit y),show (x*y).val%2 = _ from low_mul eq x y]
  apply sq_eq_one_iff.mp
  rw [vertical,mul_pow,sq,ex]
  have xx : lowBit x < 2 := Nat.mod_lt _ (by decide)
  have yy : lowBit y < 2 := Nat.mod_lt _ (by decide)
  unfold shearPhase
  have cases' (b : ℕ) (h : b < 2) : b = 0 ∨ b = 1 := by omega
  rcases cases' _ xx with hx|hx <;> rcases cases' _ yy with hy|hy <;>
    cases e <;> simp [hx,hy,Complex.I_sq]

open scoped Classical in
def colourSign (M : ℕ) (e : Bool) (x y : ZMod N) : ℤ :=
  if vertical M e x y = 1 then 1 else -1

theorem cast_sign (eq : N=4*M) (odd : Odd M) (e : Bool) (x y : ZMod N) :
    (colourSign M e x y:ℂ) = vertical M e x y := by
  unfold colourSign
  split
  next h => simp [h]
  next h => simpa using ((vertical_sign eq odd e x y).resolve_left h).symm

theorem decompose (eq : N=4*M) (odd : Odd M) (e : Bool) (x y : ZMod N) :
    twisted (shearPhase e) x y =
      ↑(colourSign M e x y) * ZMod.stdAddChar ((horiz M x)*y) := by
  rw [cast_sign eq odd,twisted,vertical,mul_right_comm,← AddChar.map_add_eq_mul,horiz,
    sub_mul,nsmul_eq_mul,nsmul_eq_mul,mul_assoc,add_sub_cancel]

theorem ratio (eq : N=4*M) (odd : Odd M) (e : Bool) (x z y : ZMod N) :
    twisted (shearPhase e) x y * star (twisted (shearPhase e) z y) =
      ↑(colourSign M e x y * colourSign M e z y) *
      ZMod.stdAddChar (horiz M (x-z)) ^ y.val := by
  rw [decompose eq odd,decompose eq odd,star_mul,star_char,← AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm y]
  have diff : horiz M (x-z) = horiz M x - horiz M z := by
    unfold horiz
    rw [nsmul_sub]; abel
  rw [diff,sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,Int.cast_mul,
    star_intCast]
  ring

end OrderFour.Rect
