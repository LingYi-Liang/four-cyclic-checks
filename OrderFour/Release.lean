import OrderFour.Slopes
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

variable [NeZero q] {a : Counts} {f : Groups q} {b : Fin q → Counts}

def OddSep (b : Fin q → Counts) :=
  ∃ i j, i≠j ∧ ((b i).h1>0 ∨ (b i).h2>0) ∧ ((b j).l1>0 ∨ (b j).l3>0)

def TwoSep (b : Fin q → Counts) :=
  ∃ i j, i≠j ∧ ((b i).h1>0 ∨ (b i).h2>0) ∧ (b j).l2>0

/-- A release is specified by actual child counts, the three
comparisons with the anchors, and the two mixed-difference rules
from row pairs at the released level. -/
structure Release (a : Counts) (b : Fin q → Counts) (f : Groups q) : Prop where
  big : 1<q
  odd : Odd q
  nn : ∀ i, nonnegative (b i)
  h1 : ∑ i, (b i).h1=a.h1
  h2 : ∑ i, (b i).h2=a.h2
  l1 : ∑ i, (b i).l1=a.l1
  l2 : ∑ i, (b i).l2=a.l2
  l3 : ∑ i, (b i).l3=a.l3
  column : ∀ z w c, newColumn f z w c → ∀ i j, Anchor (delta (b i) (b j)) w c
  row : OddSep b → ∀ z, slope (E (f z)) (E (f 0)) ∧ slope (O (f z)) (O (f 0))
  second : TwoSep b → ∀ z, slope (T (f z)) (T (f 0))

def Winner (b : Fin q → Counts) (f : Groups q) :=
  hasEven f ∧ hasOdd f ∧ ∃ i j, (b i).h1≠(b j).h1

variable (step : Release a b f) (inv : Invariant a) (current : Live a (f 0))

omit [NeZero q] in
theorem positive_cell (x : Fin q → ℤ) (pos : 0<∑ i, x i) : ∃ i, 0<x i := by
  by_contra! h
  exact pos.not_ge (sum_nonpos (fun i _ => h i))

omit [NeZero q] in
theorem collected (x : Fin q → ℤ) (i : Fin q) (off : ∀ j, j≠i → x j=0) :
    ∑ j, x j=x i := sum_eq_single_of_mem i (mem_univ i) (fun j _ h => off j h)

include step inv

theorem Release.first : ∃ i, (b i).h1>0 :=
  positive_cell (fun i => (b i).h1) (by rw [step.h1];exact inv.positive)

theorem Release.other : ∃ i, (b i).l1>0 :=
  positive_cell (fun i => (b i).l1) (by rw [step.l1];exact inv.odd_part)

theorem Release.concentrated (no : ¬OddSep b) :
    ∃ i, (b i).h1=a.h1 ∧ (b i).h2=a.h2 ∧ (b i).l1=a.l1 ∧ (b i).l3=a.l3 ∧
      ∀ j, j≠i → (b j).h1=0 ∧ (b j).h2=0 ∧ (b j).l1=0 ∧ (b j).l3=0 := by
  obtain ⟨i,hi⟩ := step.first inv
  obtain ⟨k,hk⟩ := step.other inv
  have ik : i=k := by
    by_contra ne
    exact no ⟨i,k,ne,Or.inl hi,Or.inl hk⟩
  subst k
  have all (j) (ne : j≠i) : (b j).h1=0 ∧ (b j).h2=0 ∧ (b j).l1=0 ∧ (b j).l3=0 := by
    obtain ⟨_,aa,bb,cc,_,dd⟩ := step.nn j
    have n1 : ¬ ((b j).h1>0 ∨ (b j).h2>0) :=
      fun h => no ⟨j,i,ne,h,Or.inl hk⟩
    have n2 : ¬ ((b j).l1>0 ∨ (b j).l3>0) :=
      fun h => no ⟨i,j,ne.symm,Or.inl hi,h⟩
    omega
  exact ⟨i,(collected (fun j => (b j).h1) i (fun j h => (all j h).1)).symm.trans step.h1,
    (collected (fun j => (b j).h2) i (fun j h => (all j h).2.1)).symm.trans step.h2,
    (collected (fun j => (b j).l1) i (fun j h => (all j h).2.2.1)).symm.trans step.l1,
    (collected (fun j => (b j).l3) i (fun j h => (all j h).2.2.2)).symm.trans step.l3,all⟩

include current
omit inv in
theorem Release.both (sep : OddSep b) : hasEven f ∧ hasOdd f :=
  both_parities step.big current (fun z => (step.row sep z).1) (fun z => (step.row sep z).2)

omit inv in
theorem Release.winner (sep : OddSep b) (diff : ∃ i j, (b i).h1≠(b j).h1) :
    Winner b f :=
  ⟨(step.both current sep).1,(step.both current sep).2,diff⟩

end OrderFour.Ternary
