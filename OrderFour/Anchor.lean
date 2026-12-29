import OrderFour.WholeCases
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

/-- The six disjoint row cells at a node in the q-tree. The same
coordinates are used for a difference of two sets of child counts. -/
structure Counts where
  h0 : ℤ
  h1 : ℤ
  h2 : ℤ
  l1 : ℤ
  l2 : ℤ
  l3 : ℤ

def nonnegative (a : Counts) :=
  0 ≤ a.h0 ∧ 0 ≤ a.h1 ∧ 0 ≤ a.h2 ∧ 0 ≤ a.l1 ∧ 0 ≤ a.l2 ∧ 0 ≤ a.l3

def delta (a b : Counts) : Counts :=
  ⟨a.h0-b.h0,a.h1-b.h1,a.h2-b.h2,a.l1-b.l1,a.l2-b.l2,a.l3-b.l3⟩

def evenColour (c : Fin 4) := c.val=0 ∨ c.val=2
def sign (c : Fin 4) : ℤ := if c.val=1 then 1 else -1

/-- Real part of a fourth-root comparison after removing the common
ternary count. The vanished imaginary part is recorded separately. -/
def J (a : Counts) (i : ℕ) : ℤ :=
  if i%4=0 then a.h0-a.h1+a.l1+a.l2+a.l3 else
  if i%4=2 then a.h0-a.h1-a.l1+a.l2-a.l3 else a.h0-a.h1-a.l2

/-- The three anchor colours are numbered 0,1,2. Their ternary
letters are listed in that order. These are integer equalities
between two q-children, including the anchor with matching letter. -/
def Anchor (a : Counts) (w : Fin 3) (c : Fin 4) :=
  a.h1=a.h2 ∧ a.l1=a.l3 ∧
  ∀ j : Fin 3, J a (c.val+4-j.val)=(if w=j then -3*a.h1 else 0)

variable {a : Counts} {w : Fin 3} {c : Fin 4}

theorem Anchor.even (h : Anchor a w c) (e : evenColour c) :
    (a.h1=0 → a.l1=0 ∧ a.l2=0 ∧ a.l3=0) ∧
    (4*a.l1=0 ∨ 4*a.l1=3*a.h1 ∨ 4*a.l1= -3*a.h1) := by
  have v := h.2.1
  have h0 := h.2.2 0
  have h1 := h.2.2 1
  have h2 := h.2.2 2
  rcases e with e|e <;> norm_num [J,e] at h0 h1 h2 <;> omega

theorem Anchor.odd (h : Anchor a w c) (e : ¬evenColour c) :
    a.h0-a.h1=a.l2 ∧ (a.h1 ≠ 0 → w.val=1) ∧
      2*a.l2+3*a.h1+2*sign c*a.l1=0 := by
  have v := h.2.1
  have h0 := h.2.2 0
  have h1 := h.2.2 1
  have h2 := h.2.2 2
  unfold evenColour at e
  rcases show c.val=1 ∨ c.val=3 by omega with e|e <;>
    norm_num [J,e,sign] at h0 h1 h2 ⊢ <;> omega

structure Invariant (a : Counts) : Prop where
  positive : 0<a.h1
  mod4 : a.h1%4=2
  equal : a.h1=a.h2
  odd_part : 0<a.l1
  opposite : a.l1=a.l3
  parity : (a.l2+3*(a.h1/2)-a.l1)%2=1

theorem initial (d l r : ℤ) (pos : 0<d) (lp : 0<l) (m : (3*d+4*l)%4=2) :
    Invariant ⟨r,d,d,l,l,l⟩ := by
  constructor <;> dsimp <;> omega

theorem Invariant.no_even {b : Counts} (h : Invariant a)
    (rel : Anchor b w c) (d : b.h1=a.h1) (l : b.l1=a.l1) :
    ¬evenColour c := by
  intro e
  have := (rel.even e).2
  have := h.mod4
  have := h.odd_part
  omega

end OrderFour.Ternary
