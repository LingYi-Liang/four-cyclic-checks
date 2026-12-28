import OrderFour.Readout
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/- Reduced operator identities and the comparison of the two sign
matrices. Characteristic-zero commutations, construction of the
projections, reduction of coefficients and isolation of the blocks
are the inputs to these calculations. -/
set_option autoImplicit false
namespace OrderFour.Bridge
variable {R : Type*} [Ring R]

/-- L is the low projection, D the low digit, E the high digit,
C the high column sign and N the complement of the low column sign.
F denotes the common odd matrix after reduction. -/
structure Reduced (N C D E L F : R) : Prop where
  charTwo : ∀ a : R, a+a=0
  dn : D*N=N*D
  dl : D*L=L*D
  ln : L*N=N*L
  el : E*L=L*E
  fixed : C*N=N
  van : N*F=0
  low : D*C*L=C*(1-D)*L
  high : (1-N)*E*(1-L)=(1-E)*(1-N)*(1-L)

variable {N C D E L F : R}

theorem Reduced.exchange (h : Reduced N C D E L F) :
    (N*E+E*N)*(1-L)=(1-N)*(1-L) := by
  let H := 1 - L
  have neg (x : R) : -x=x := neg_eq_of_add_eq_zero_left (h.charTwo x)
  have hi : (1-N)*E*H=(1-E)*(1-N)*H := h.high
  rw [sub_mul 1 N E,one_mul,sub_mul,sub_mul 1 E (1-N),one_mul,
     sub_mul (1-N) (E*(1-N)) H, mul_sub E 1 N, mul_one,
     sub_mul E (E*N) H] at hi
  simp only [sub_eq_add_neg,neg] at hi
  change (N*E+E*N)*H=(1-N)*H
  rw [add_mul]
  calc
    N*E*H + E*N*H = E*H + (E*H + N*E*H) + E*N*H := by
      rw [← add_assoc (E*H),h.charTwo,zero_add]
    _ = _ := by
      rw [hi]
      simp only [sub_eq_add_neg,neg]
      generalize E * H = a at *
      generalize E * N * H = b at *
      have aa := h.charTwo a
      have bb := h.charTwo b
      calc
        _ = (1+N)*H + (a+a) + (b+b) := by abel
        _ = _ := by rw [aa,bb,add_zero,add_zero]

theorem Reduced.read (h : Reduced N C D E L F) : N*E*F = (1-L)*F :=
  Readout.detect N L E F
    (Readout.eraseLow h.charTwo N L D C h.dn h.dl h.ln h.fixed h.low)
    h.van h.el h.exchange

theorem agree {L' : R} (h : Reduced N C D E L F) (h' : Reduced N C D (E+D) L' F) :
    (1-L)*F = (1-L')*F :=
  h.read.symm.trans ((Readout.shear N D E F h.dn h.van).symm.trans h'.read)

/-- An entry of the odd matrix remains nonzero at the chosen prime.
One can therefore read off the two Boolean masks entry by entry. -/
theorem sameMask {A : Type*} [Zero A] {L' : R}
    (h : Reduced N C D E L F) (h' : Reduced N C D (E+D) L' F)
    (entry : R → A) (nz : entry F ≠ 0) (u v : Bool)
    (first : entry ((1-L)*F) = if u then entry F else 0)
    (second : entry ((1-L')*F) = if v then entry F else 0) : u = v := by
  have e := first.symm.trans ((congrArg entry (agree h h')).trans second)
  cases u <;> cases v <;> simp_all only [Bool.false_eq_true,if_false,if_true,ne_eq,
    eq_comm]


section Block
variable {K : Type*} [Field K] [CharZero K]

def Cross (a b c d : K) : Prop := a*d = -(b*c)

omit [CharZero K] in
/-- c' and d' are the conjugate entries of the second row. -/
theorem crossOfOrthogonal (a b c d c' d' s : K) (pos : s ≠ 0)
    (orth : a*c' + b*d' = 0) (hc : c'*c = s) (hd : d'*d = s) :
    Cross a b c d := by
  apply mul_right_cancel₀ pos
  calc
    a * d * s = a*c'*(c*d) := by rw [← hc]; ring
    _ = -(b*d')*(c*d) := by rw [eq_neg_of_add_eq_zero_left orth]
    _ = -(b*c)*s := by rw [← hd]; ring

def sign (i g : Bool) (z : K) : K := if i && g then -z else z

theorem lowOrColumn (i i' g g' : Bool) {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0)
    (base : Cross a b c d)
    (alt : Cross (sign i g a) (sign i g' b) (sign i' g c) (sign i' g' d)) :
    i = i' ∨ g = g' := by
  have bad : b*c ≠ -(b*c) := by
    intro e
    have h : (2 : K) * (b*c) = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr e
    exact mul_ne_zero (by norm_num) (mul_ne_zero hb hc) h
  unfold Cross at base alt
  cases i <;> cases i' <;> cases g <;> cases g' <;>
    simp [sign,base] at alt ⊢ <;> first | exact bad alt | exact bad alt.symm

/-- The correction is a row or a column factor on the surviving
support. Its value may be any scalar for the cross identity. -/
def factor (w : K) (i g : Bool) : K := if i && g then w else 1

omit [CharZero K] in
theorem restore (w : K) (i i' g g' : Bool) {a b c d : K}
    (base : Cross a b c d) (constant : i=i' ∨ g=g') :
    Cross (factor w i g*a) (factor w i g'*b)
      (factor w i' g*c) (factor w i' g'*d) := by
  unfold Cross at base ⊢
  have he : factor w i g * factor w i' g' = factor w i g' * factor w i' g := by
    rcases constant with rfl|rfl
    · exact mul_comm _ _
    · rfl
  rw [mul_mul_mul_comm (factor w i g) a, he, base]
  ring

omit [CharZero K] in
/-- Flatness is preserved by factors of modulus one. Taking c' and
d' to be the conjugate entries gives the restored row orthogonality. -/
theorem orthogonalOfCross {a b c d c' d' : K} (hc : c'*c = d'*d)
    (nc : c ≠ 0) (nd : d ≠ 0) (h : Cross a b c d) : a*c' + b*d' = 0 := by
  apply mul_right_cancel₀ (mul_ne_zero nc nd)
  calc
    (a*c' + b*d') * (c*d) = a*d*(c'*c) + b*c*(d'*d) := by ring
    _ = 0 * (c*d) := by rw [hc,show a*d = -(b*c) from h];ring

end Block
end OrderFour.Bridge
