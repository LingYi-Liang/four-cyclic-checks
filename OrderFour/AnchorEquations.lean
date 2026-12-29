import OrderFour.FourthTables
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

open Rect Contrast
variable {N M p a b : ℕ} [NeZero N] {A B : Finset (ZMod N)} {d : ZMod N}


variable {n : ℕ} [NeZero n]

def code (c : Fin 4) (j : Fin 3) : ZMod 4 := ((c.val+4-j.val:ℕ):ZMod 4)

def central (a : Counts) (d : ZMod 4) (b : Bool) : ℤ :=
  a.h0 * component b 0 + a.l1 * component b d +
  a.l2 * component b (2*d) + a.l3 * component b (3*d)

def entry (a : Counts) (d : ZMod 4) (b : Bool) (j : Fin 3) :=
  if j.val=0 then central a d b else
  if j.val=1 then a.h1 * component b 0 else a.h2 * component b 0

def Equations (a : Counts) (w : Fin 3) (c : Fin 4) :=
  ∀ j : Fin 3, ∀ b : Bool,
    if w=j then ∑ r, entry a (code c j) b r=0
    else ∀ i k, entry a (code c j) b i=entry a (code c j) b k

omit [NeZero N] [NeZero n] in
theorem real_center (a : Counts) (c : Fin 4) (j : Fin 3) :
    central a (code c j) false=J a (c.val+4-j.val)+a.h1 := by
  have e : ∀ c : Fin 4, ∀ j : Fin 3,
      let z := c.val+4-j.val
      component false (code c j)=(if z%4=0 then 1 else if z%4=2 then -1 else 0) ∧
      component false (2*code c j)=(if z%4=0 then 1 else if z%4=2 then 1 else -1) ∧
      component false (3*code c j)=component false (code c j) := by decide
  obtain ⟨x,y,t⟩ := e c j
  rw [central,show component false 0=1 by decide,t,x,y,J]
  split_ifs <;> ring

omit [NeZero N] [NeZero n] in
theorem imag_center (a : Counts) (c : Fin 4) :
    ∃ j : Fin 3, central a (code c j) true=a.l1-a.l3 ∨
      central a (code c j) true=a.l3-a.l1 := by
  have e : ∀ c : Fin 4, ∃ j : Fin 3,
      component true (2*code c j)=0 ∧
      component true (3*code c j)= -component true (code c j) ∧
      (component true (code c j)=1 ∨ component true (code c j)= -1) := by decide
  obtain ⟨j,p,q,l⟩ := e c
  refine ⟨j,?_⟩
  rw [central,p,show component true 0=0 by decide,q]
  rcases l with h|h
  · left;rw [h];ring
  · right;rw [h];ring

omit [NeZero N] [NeZero n] in
theorem Equations.anchor {a : Counts} {w : Fin 3} {c : Fin 4} (e : Equations a w c) :
    Anchor a w c := by
  have same : a.h1=a.h2 := by
    obtain ⟨j,ne⟩ := other_digit (by decide : 1<3) w
    have h := e j false
    rw [if_neg ne.symm] at h
    simpa [entry,show component false 0=1 by decide] using h 1 2
  have imag : a.l1=a.l3 := by
    obtain ⟨j,m⟩ := imag_center a c
    have h := e j true
    have z : central a (code c j) true=0 := by
      split at h
      · rw [Fin.sum_univ_three] at h
        norm_num [entry,show component true 0=0 by decide] at h
        exact h
      simpa [entry,show component true 0=0 by decide] using h 0 1
    omega
  refine ⟨same,imag,fun j => ?_⟩
  have h := e j false
  have g := real_center a c j
  split
  next eq =>
    rw [if_pos eq,Fin.sum_univ_three] at h
    norm_num [entry,show component false 0=1 by decide] at h
    omega
  next ne =>
    rw [if_neg ne] at h
    have k := h 0 1
    norm_num [entry,show component false 0=1 by decide] at k
    omega

end OrderFour.Ternary
