import OrderFour.OpeningTree
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Tiling.Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

open Histories Atoms Tiling
variable {D W : Finset (Cyclic p q a b)}
variable {c t : Cyclic p q a b → Bool}
variable {H H' : Cyclic p q a b → Cyclic p q a b → Finset (Fin a)}
variable {G G' : Cyclic p q a b → Cyclic p q a b → Finset (Fin b)}
variable {τ : Perms p} {σ : Perms q}


variable {x z : ↥A} {y w : ↥B}

variable {n : ℕ}

abbrev turn {d : ℕ} (s : ↥A → ↥B → Finset (Fin d)) :=
  fun y x => OrderFour.Pure.flip (s x y)

def Cut.turn (g : Cut h e l r) (sp : Spectral A B) :
    Cut h e (History.turn l) (History.turn r) where
  rows := g.cols
  cols := g.rows
  rg := g.cg
  cg := g.rg
  gate := g.gate.reverse sp (Nat.mul_assoc _ _ _)
  preL := g.postL
  preR := g.postR
  postL := g.preL
  postR := g.preR
  before := g.after
  after := g.before
  fixedPre := g.fixedPost
  fixedPost := g.fixedPre
  masks := by
    intro y x hy hx
    obtain ⟨a,b⟩ := g.masks x y hx hy
    constructor
    · ext i
      simp only [History.turn,a,OrderFour.Pure.mem_flip,mem_union,Fin.rev_rev,or_comm]
    · ext i
      simp only [History.turn,b,OrderFour.Pure.mem_flip,mem_union,Fin.rev_rev,or_comm]

/-- One orientation at the start, without an input polarity mask. -/
structure Entrance (h : Primes p q) (e : Bool) (l : ↥A → ↥B → Finset (Fin a))
    (r : ↥A → ↥B → Finset (Fin b)) (n : ℕ) where
  cuts : Fin n → Cut h e l r
  atRow : ↥A → ↥B → Fin n
  left : Fin n → ℕ
  right : Fin n → ℕ
  member : ∀ (x : ↥A) (j : ↥B), x.val ∈ (cuts (atRow x j)).rows ∧
    j.val ∈ (cuts (atRow x j)).cols
  initial : ∀ j, OpeningTree (PlanL h A (fun x => l x j)) (PlanR h A (fun x => r x j))
    (fun x => atRow x j) left right univ 0 0
  columns : ∀ i, ∀ y ∈ (cuts i).cols, ∀ w ∈ (cuts i).cols,
    prefixOf (lettersP h y) (a-left i)=prefixOf (lettersP h w) (a-left i) ∧
    prefixOf (lettersQ h y) (b-right i)=prefixOf (lettersQ h w) (b-right i)
  rows : ∀ i, ∀ x ∈ (cuts i).rows, ∀ z ∈ A, z ∈ (cuts i).rows ↔
    prefixOf (lettersP h x) (left i)=prefixOf (lettersP h z) (left i) ∧
    prefixOf (lettersQ h x) (right i)=prefixOf (lettersQ h z) (right i)

def Entrance.stops (g : Entrance h e l r n) (run : Sweep h e u v l r)
    (read : ∀ x j, f x j=decide (ByLow (g.cuts (g.atRow x j)).cols (g.cuts (g.atRow x j)).cg)) :
    Stops h e u v f l r where
  sweep := run
  nl := fun x j => g.left (g.atRow x j)
  nr := fun x j => g.right (g.atRow x j)
  cut := fun x j => g.cuts (g.atRow x j)
  inside := g.member
  direction := read
  parent := fun x j z => g.rows _ _ (g.member x j).1 _ z.property
  same := by
    intro x j z hz
    have p := (g.rows _ _ (g.member x j).1 _ z.property).mp hz
    have a := ((g.initial j).from_root x).2 z (by
      apply memBucket.mpr
      simp only [Fits,trace_digits,prefix_length]
      exact p)
    rw [a]
    exact ⟨rfl,rfl,rfl⟩
  dual := fun x j w hw => g.columns _ _ (g.member x j).2 w hw
  route := fun x j => ((g.initial j).from_root x).1

end OrderFour.History
