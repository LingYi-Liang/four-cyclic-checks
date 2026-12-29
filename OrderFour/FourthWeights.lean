import OrderFour.BothTrees
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

open Rect Contrast
variable {N M p a b : ℕ} [NeZero N] {A B : Finset (ZMod N)} {d : ZMod N}

def fourth (N M : ℕ) [NeZero N] := ZMod.stdAddChar (M^2 • (1 : ZMod N))

def component (b : Bool) (v : ZMod 4) : ℤ :=
  if b then (if v.val=1 then 1 else if v.val=3 then -1 else 0)
  else (if v.val=0 then 1 else if v.val=2 then -1 else 0)

def mark (eq : N=4*M) (b : Bool) (d y : ZMod N) :=
  component b (colour eq y * colour eq d)

theorem fourth_square (eq : N=4*M) (odd : Odd M) : fourth N M ^ 2= -1 := by
  have pos : 1<N := by
    have := NeZero.pos N
    omega
  have one : (1:ZMod N).val=1 := by simpa using ZMod.val_cast_of_lt pos
  have sign := half_phase eq (1:ZMod N)
  rw [one,pow_one] at sign
  rw [fourth,← AddChar.map_nsmul_eq_pow,← mul_smul,show 2*M^2=M*(2*M) by ring,
    mul_smul,AddChar.map_nsmul_eq_pow,sign,odd.neg_one_pow]

theorem real_imag {z : ℂ} (sq : z^2= -1) (u : ZMod 4) :
    z^u.val=(component false u:ℂ)+z*(component true u:ℂ) := by
  have cases' : ∀ k : ZMod 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
  rcases cases' u with rfl|rfl|rfl|rfl <;> norm_num [component,show (1:ZMod 4).val=1 by decide, show (2:ZMod 4).val=2 by decide,show (3:ZMod 4).val=3 by decide]
  · exact sq
  · rw [show (3:ℕ)=2+1 from rfl,pow_succ,sq];ring

theorem fourth_split (eq : N=4*M) (odd : Odd M) (d y : ZMod N) :
    ZMod.stdAddChar (y*d)=
      ((mark eq false d y:ℂ)+fourth N M*(mark eq true d y:ℂ)) *
        ZMod.stdAddChar (horiz M d)^y.val := by
  have sq := fourth_square eq odd
  have one : fourth N M ^ 4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq,neg_one_sq]
  rw [mark,mark,← real_imag sq,← map_mul,colour_val]
  have split : fourth N M ^ (y*d).val =
      ZMod.stdAddChar (M^2 • (y*d)) := by
    rw [fourth,← AddChar.map_nsmul_eq_pow,smul_comm,nsmul_one,ZMod.natCast_zmod_val]
  have mod4 : fourth N M ^ ((y*d).val%4) = fourth N M ^ (y*d).val := by
    conv => rhs; rw [← Nat.mod_add_div (y*d).val 4,pow_add,pow_mul,one,one_pow,mul_one]
  rw [mod4,split,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul y.val,
    ZMod.natCast_zmod_val,← AddChar.map_add_eq_mul,horiz,mul_sub,
    nsmul_eq_mul,nsmul_eq_mul,mul_left_comm y,add_sub_cancel]

theorem fourth_twist (eq : N=4*M) (odd : Odd M) (d y : ZMod N) :
    ZMod.stdAddChar (y*d)*(-1:ℂ)^(y*d).val =
      ((mark eq false d y:ℂ)-fourth N M*(mark eq true d y:ℂ)) *
        ZMod.stdAddChar (horiz M d)^y.val := by
  rw [fourth_split eq odd,mul_right_comm]
  have f := colour_val eq (y*d)
  rw [map_mul] at f
  let u := colour eq y*colour eq d
  have cases' : ∀ k : ZMod 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
  have h : (-1:ℂ)^(y*d).val=(-1:ℂ)^u.val := by
    change (-1:ℂ)^(y*d).val=(-1:ℂ)^(colour eq y*colour eq d).val
    rw [f]
    conv => lhs;rw [← Nat.mod_add_div (y*d).val 4,pow_add,pow_mul]
    norm_num
  rw [h,mark,mark]
  change ((component false u:ℂ)+fourth N M*(component true u:ℂ)) * _ * _ =
    ((component false u:ℂ)-fourth N M*(component true u:ℂ)) * _
  rcases cases' u with h|h|h|h <;> rw [h] <;> norm_num [component,show (1:ZMod 4).val=1 by decide, show (2:ZMod 4).val=2 by decide,show (3:ZMod 4).val=3 by decide]

end OrderFour.Ternary
