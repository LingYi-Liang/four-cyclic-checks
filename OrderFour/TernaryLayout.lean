import OrderFour.BoxTotals
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}


/-- Odd origins at the common prefixes, row colour zero on the
two arms, and the three column colours numbered zero to two.
The labels are the physical CRT digits, in an arbitrary order. -/
structure Layout (q a b u v c d : ℕ) [NeZero q] (eq : N=4*M)
    (A B D : Finset (ZMod N)) where
  primes : Primes 3 q
  size : N=4*(3^a*q^b)
  split3 : a=u+1+c
  splitQ : b=v+1+d
  odd : Odd M
  sp : Spectral A B
  whole : ∀ x, x ∈ D ↔ x ∈ A ∧ boxAt q u v 0 0 x
  narrow : ∀ x ∈ D, colour eq x≠0 → boxAt q (u+1) (v+1) 0 0 x
  cross : ∀ x ∈ D, atNode 3 (u+1) 0 x ∨ atNode q (v+1) 0 x
  arm : ∃ x ∈ D, ¬atNode q (v+1) 0 x
  tag : Fin 3 ≃ Fin 3
  packet : Fin 3 → Finset (ZMod N)
  sat : ∀ j, Saturated A B (fun x y => ZMod.stdAddChar (x*y)) D (packet j)
  anchors : ∀ j, ∀ y ∈ packet j,
    boxAt q (c+1) (d+1) (child 3 c 0 (tag j)) 0 y ∧ colour eq y=(j.val:ZMod 4)

variable [NeZero q] {u v c d : ℕ}
variable (g : Layout q a b u v c d eq A B D)


def six (eq : N=4*M) (D : Finset (ZMod N)) (q u r h : ℕ) : Counts :=
  let a := fun i => byColour eq D q (u+1) r (child 3 u 0 i) h
  ⟨a 0 0,a 1 0,a 2 0,a 0 1,a 0 2,a 0 3⟩

def Layout.listed (r : ℕ) : Columns :=
  fun w => byColour eq B q (c+1) r (child 3 c 0 (g.tag w)) 0

def Layout.groups (r : ℕ) : Groups q :=
  fun z w => byColour eq B q (c+1) (r+1) (child 3 c 0 (g.tag w)) (child q r 0 z)

include g

theorem Layout.row (hx : x ∈ D) : boxAt q u v 0 0 x := ((g.whole x).mp hx).2

theorem Layout.inside : D ⊆ A := fun x hx => ((g.whole x).mp hx).1

theorem Layout.cards (r h) (i : Fin 3) :
    byColour eq D q (u+1) r (child 3 u 0 i) h = cellCounts (six eq D q u r h) i := by
  have no (i : Fin 3) (k : Fin 4) (hi : i≠0) (hk : k≠0) :
      byColour eq D q (u+1) r (child 3 u 0 i) h k=0 := by
    by_contra nz
    obtain ⟨x,hx,⟨l,_⟩,t⟩ := in_box nz
    have ne : colour eq x≠0 := by
      rw [t];exact fun m => hk (Fin.ext (by
        rw [← ZMod.val_natCast_of_lt k.isLt,m];rfl))
    have s := (g.narrow _ hx ne).1
    rw [← child_zero (p:=3) u] at s
    exact (child_differ l s hi).ne rfl
  funext k
  fin_cases i <;> fin_cases k <;>
    first | rfl | exact no _ _ (by decide) (by decide)

theorem Layout.pooling (r) : g.listed r=pool (g.groups r) := by
  funext i j
  exact (byColour_right eq B (c+1) r (child 3 c 0 (g.tag i)) 0 j).symm

theorem Layout.old (r) : g.groups r 0=g.listed (r+1) := by
  funext i
  simp only [Layout.groups,Layout.listed,child_zero]

theorem Layout.found {z : Fin q} {i : Fin 3} {k : Fin 4}
    (new : newColumn (g.groups r) z i k) :
    ∃ y ∈ B, atNode 3 (c+1) (child 3 c 0 (g.tag i)) y ∧
      atNode q (r+1) (child q r 0 z) y ∧ colour eq y=(k.val:ZMod 4) := by
  obtain ⟨y,hy,⟨h1,h2⟩,f⟩ := in_box new.2
  exact ⟨y,hy,h1,h2,f⟩

end OrderFour.Ternary
