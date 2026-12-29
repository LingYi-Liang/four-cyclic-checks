import OrderFour.GridCounts
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

open Rect Contrast
variable {N M p a b : ℕ} [NeZero N] {A B : Finset (ZMod N)} {d : ZMod N}


variable {n : ℕ} [NeZero n]

variable {D V : Finset (ZMod N)} {eq : N=4*M}
variable {w : Fin 3} {c : Fin 4}



variable [NeZero q] {v : Counts} {rows : Fin q → Counts} {f : Groups q}

/-- The only inputs at this level are group counts and residue
assignments, together with the actual saturated anchor rectangles.
The equations in Release are derived from them. -/
def RowsAt (eq : N=4*M) (A B : Finset (ZMod N)) (f : Groups q)
    (condition : ZMod 4 → Prop) :=
  ∃ x ∈ A, ∃ z ∈ A, x≠z ∧ condition (colour eq (x-z)) ∧
    ∃ g : Face 3 q (period (x-z)) (Fin 3) (Fin q),
      ∀ i j, population eq B (g.cell i j)=f j i

structure Data (eq : N=4*M) (A B D : Finset (ZMod N))
    (v : Counts) (rows : Fin q → Counts) (f : Groups q) : Prop where
  nn : ∀ i, nonnegative (rows i)
  h1 : ∑ i, (rows i).h1=v.h1
  h2 : ∑ i, (rows i).h2=v.h2
  l1 : ∑ i, (rows i).l1=v.l1
  l2 : ∑ i, (rows i).l2=v.l2
  l3 : ∑ i, (rows i).l3=v.l3
  column : ∀ z w c, newColumn f z w c → ∀ i k, ∃ y ∈ B, ∀ j : Fin 3,
    ∃ V, Saturated A B (fun x y => ZMod.stdAddChar (x*y)) D V ∧ y ∉ V ∧
      ∃ w' ∈ V, AtAnchor q eq D (y-w') (fun h => if h then rows k else rows i) w c j
  first : OddSep rows → RowsAt eq A B f (fun z => z=1 ∨ z=3)
  second : TwoSep rows → RowsAt eq A B f (fun z => z=2)

omit [NeZero n] in
theorem Data.convert (sp : Spectral A B) (h : Primes 3 q) (odd : Odd M)
    (data : Data eq A B D v rows f) : Release v rows f := by
  refine ⟨h.right.one_lt,Nat.coprime_two_left.mp h.cq,data.nn,data.h1,data.h2,
    data.l1,data.l2,data.l3,?_,?_,?_⟩
  · intro z w c new i k
    obtain ⟨y,mem,actual⟩ := data.column z w c new i k
    exact anchor_from_spectrum (v:=fun b => if b then rows k else rows i)
      sp odd h.right mem actual
  · intro sep z
    obtain ⟨x,hx,y,hy,ne,c,g,lab⟩ := data.first sep
    have : NeZero (period (x-y)) := ⟨(addOrderOf_pos _).ne'⟩
    have zero := sp.symm.2.2 _ hx _ hy ne
    have a1 := g.real_odd (f:=fun i j => f j i) h.left h.right odd zero rfl lab c
    have a2 := g.imag_odd (f:=fun i j => f j i) h.left h.right odd zero rfl lab c
    constructor
    · intro i k
      have m := a1 i k z 0
      dsimp only at m
      unfold E
      omega
    · intro i k
      have m := a2 i k z 0
      dsimp only at m
      unfold O
      omega
  · intro sep z i k
    obtain ⟨x,hx,y,hy,ne,c,g,lab⟩ := data.second sep
    have : NeZero (period (x-y)) := ⟨(addOrderOf_pos _).ne'⟩
    have zero := sp.symm.2.2 _ hx _ hy ne
    have e := g.two (f:=fun i j => f j i) h.left h.right odd zero rfl lab c i k z 0
    dsimp only at e
    unfold T
    omega

end OrderFour.Ternary
