import OrderFour.AnchorEquations
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

open Rect Contrast
variable {N M p a b : ℕ} [NeZero N] {A B : Finset (ZMod N)} {d : ZMod N}


variable {n : ℕ} [NeZero n]

variable {I J' : Type}

/-- CRT labels of a cross of last letters. The increments can be in
any order. The two base coordinates are independent. -/
structure Face (p q n : ℕ) (I J' : Type) where
  a : ℕ
  b : ℕ
  size : n=p^a*q^b
  base : ZMod n
  row : I → ZMod n
  col : J' → ZMod n
  rowPeriod : ∀ i, p • row i=0
  colPeriod : ∀ k, q • col k=0

def Face.cell (g : Face p q n I J') (i : I) (k : J') :=
  g.base+g.row i+g.col k

theorem Face.law (g : Face p q n I J') (hp : p.Prime) (hq : q.Prime)
    (eq : N=4*M) (odd : Odd M) (zero : mask B d=0)
    (order : addOrderOf (4 • d)=n) (b0 : Bool) :
    Tables.Additive (fun i j => signed B eq b0 d (g.cell i j)) := by
  intro i l j k
  dsimp only
  let u := g.row l-g.row i
  let v := g.col k-g.col j
  have left : p • u=0 := by unfold u;rw [smul_sub,g.rowPeriod,g.rowPeriod,sub_self]
  have right : q • v=0 := by unfold v;rw [smul_sub,g.colPeriod,g.colPeriod,sub_self]
  have e1 : g.cell i j+u=g.cell l j := by unfold u Face.cell;abel
  have e2 : g.cell i j+v=g.cell i k := by unfold v Face.cell;abel
  have e3 : g.cell i j+u+v=g.cell l k := by unfold u v Face.cell;abel
  by_cases a : u=0
  · rw [← e3,← e2,← e1,a,add_zero,add_comm]
  by_cases b : v=0
  · rw [← e3,← e2,← e1,b,add_zero,add_zero]
  have h := fourth_comparison eq odd zero b0 order hp hq g.size u v left right a b (g.cell i j)
  rw [e3,e1,e2,add_comm (signed B eq b0 d (g.cell l j))] at h
  exact h

omit [NeZero N] [NeZero n] in
theorem entry_sub (a b : Counts) (c : ZMod 4) (u : Bool) (i : Fin 3) :
    entry (delta a b) c u i=entry a c u i-entry b c u i := by
  simp only [entry,delta,central]
  split_ifs <;> ring

/-- A comparison at a common ternary letter. If the residual
ternary order is nontrivial but constant on the row support,
an unused neighbouring label gives the same identity. -/
theorem constant_on_line (eq : N=4*M) (odd : Odd M) (zero : mask B d=0)
    (order : addOrderOf (4 • d)=n) (hq : q.Prime) (size : n=q^a)
    (b0 : Bool) (x y : ZMod n) (h : q • (y-x)=0) :
    signed B eq b0 d x=signed B eq b0 d y := by
  by_cases ne : y-x=0
  · rw [sub_eq_zero.mp ne]
  simpa using single_comparison eq odd zero b0 order hq size _ h ne x

omit [NeZero N] [NeZero n] in
theorem two_columns {H : I → J' → ℤ} (law : Tables.Additive H)
    (j k : J') (x y : I) : H x j-H x k=H y j-H y k := by
  have := law x y j k
  omega

theorem empty_neighbour (eq : N=4*M) (odd : Odd M) (zero : mask B d=0)
    (order : addOrderOf (4 • d)=n) (hp : p.Prime) (hq : q.Prime)
    (size : n=p^a*q^b) (b0 : Bool) (x y l : ZMod n)
    (left : p • l=0) (right : q • (y-x)=0) (ne : l≠0)
    (first : ∀ z ∈ B, (z.val:ZMod n)≠x+l) (second : ∀ z ∈ B, (z.val:ZMod n)≠y+l) :
    signed B eq b0 d x=signed B eq b0 d y := by
  by_cases v : y-x=0
  · rw [sub_eq_zero.mp v]
  have rule := fourth_comparison eq odd zero b0 order hp hq size l _ left right ne v x
  have miss (z : ZMod n) (m : ∀ a ∈ B, (a.val:ZMod n)≠z) : signed B eq b0 d z=0 := by
    exact sum_eq_zero fun u hu => (m _ (mem_filter.mp hu).1 (mem_filter.mp hu).2).elim
  rwa [show x+l+(y-x)=y+l by abel,show x+(y-x)=y by abel,miss _ first,miss _ second,add_zero,
      zero_add] at rule

end OrderFour.Ternary
