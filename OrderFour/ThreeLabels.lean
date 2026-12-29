import OrderFour.AcrossBlocks
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Changes
variable {V U S : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

variable {a b : ZMod N}

theorem project_colour (eq : N=4*M) (odd : Odd M) (x : ZMod N) :
    colour eq (M^2 • x) = colour eq x := by
  have h := (cofactor_kernel eq (colour eq) _).mp (odd_kills eq odd x)
  rw [horiz,map_sub,sub_eq_zero] at h
  exact h.symm

theorem projection (eq : N=4*M) (odd : Odd M) (x y : ZMod N) :
    vertical M e x y=twisted (shearPhase e) (M^2 • x) y := by
  have h : lowBit (M^2 • x) = lowBit x := by
    rw [← colour_low eq,project_colour eq odd,colour_low eq]
  rw [vertical,twisted,h,nsmul_eq_mul,nsmul_eq_mul,mul_assoc]

theorem vertical_compat (eq : N=4*M) (odd : Odd M)
    (g : contrast M e x z a=contrast M e x z b) :
    Compatible (colour eq a) (colour eq b) (colour eq x) (colour eq z) := by
  have t := (vertical_cross eq odd e x z a b).mpr g
  simp only [projection eq odd] at t
  intro same
  have low : lowBit (M^2 • x)=lowBit (M^2 • z) ∨ lowBit a=lowBit b := by
    simp only [← colour_low eq,project_colour eq odd]
    exact same.symm
  have h := congrArg (colour eq) ((cross_eq e low).mp t)
  rw [map_mul,map_sub,map_sub,map_zero,project_colour eq odd,project_colour eq odd] at h
  rw [mul_comm];exact h

theorem three_labels (eq : N=4*M) (odd : Odd M)
    (xz : colour eq x≠colour eq z) (xy : colour eq x≠colour eq y)
    (zy : colour eq z≠colour eq y) (one : contrast M e x z a=contrast M e x z b)
    (two : contrast M e x y a=contrast M e x y b) :
    colour eq a=colour eq b := by
  by_contra diff
  have three : contrast M e z y a=contrast M e z y b := by
    unfold contrast at *
    rw [via_third M e z y x a,via_third M e z y x b,one,two]
  exact zy (two_colours _ _ _ _ _ diff xz xy
    (vertical_compat eq odd one) (vertical_compat eq odd two) (vertical_compat eq odd three))

theorem vertical_one_column (eq : N=4*M) (odd : Odd M)
    (same : ∀ y ∈ T, ∀ w ∈ T, colour eq y=colour eq w) :
    RankOne (vertical M e) D T := by
  have symm : (fun x y : ZMod N => vertical M e y x) = vertical M e := by
    funext a b
    unfold vertical shearPhase
    rw [mul_comm b,mul_comm (lowBit b)]
  rw [← symm]
  exact (one_rank eq odd same).reverse

end OrderFour.Advance
