import OrderFour.Matcher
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

/-- Cut an unfiltered process at a binary change. The two fragments
are read in opposite directions. Each entry's marks are the union
of its marks in the fragments, in the same physical coordinates. -/
structure Cut (h : Primes p q) (e : Bool) (l : ↥A → ↥B → Finset (Fin a))
    (r : ↥A → ↥B → Finset (Fin b)) where
  rows : Finset (Cyclic p q a b)
  cols : Finset (Cyclic p q a b)
  rg : Cyclic p q a b → Bool
  cg : Cyclic p q a b → Bool
  gate : Switch (p^a*q^b) A B e rows cols rg cg
  preL : Cyclic p q a b → Cyclic p q a b → Finset (Fin a)
  preR : Cyclic p q a b → Cyclic p q a b → Finset (Fin b)
  postL : Cyclic p q a b → Cyclic p q a b → Finset (Fin a)
  postR : Cyclic p q a b → Cyclic p q a b → Finset (Fin b)
  before : Arrives h A B e rows cols cg preL preR
  after : Arrives h B A e cols rows rg postL postR
  fixedPre : Frozen (lettersP h) rows cols preL ∧ Frozen (lettersQ h) rows cols preR
  fixedPost : Frozen (lettersP h) cols rows postL ∧ Frozen (lettersQ h) cols rows postR
  masks : ∀ x : ↥A, ∀ y : ↥B, x.val ∈ rows → y.val ∈ cols →
    l x y=OrderFour.Pure.flip (preL x.val y.val) ∪ postL y.val x.val ∧
    r x y=OrderFour.Pure.flip (preR x.val y.val) ∪ postR y.val x.val

variable (d : Cut h e l r)

def Cut.early (τ : Perms p) (σ : Perms q) :=
  matched (lettersP h) (lettersQ h) τ σ d.preL d.preR

def Cut.late (τ : Perms p) (σ : Perms q) :=
  matched (lettersP h) (lettersQ h) (invTests τ) (invTests σ) d.postL d.postR

theorem Cut.test {x : ↥A} {y : ↥B} (hx : x.val ∈ d.rows) (hy : y.val ∈ d.cols) :
    y.val ∈ Live h A B l r τ σ x.val ↔
      d.early τ σ x.val y.val ∧ d.late τ σ y.val x.val := by
  obtain ⟨s,t⟩ := d.masks x y hx hy
  rw [Live.test,test_both (lettersP h) τ x.val y.val s,test_both (lettersQ h) σ x.val y.val t]
  exact and_and_and_comm

theorem Cut.pre (sp : Spectral A B) (two : B.card%4=2) (τ : Perms p) (σ : Perms q)
    (i : Bool) : ∃! y, y ∈ half d.cols d.cg i ∧ ∀ x ∈ d.rows, d.early τ σ x y := by
  obtain ⟨common,ok⟩ := d.before.data d.gate sp two
  obtain ⟨x,hx⟩ := (d.gate.cols false).nr
  obtain ⟨y,⟨hy,m⟩,uniq⟩ := unique_match τ σ x (ok i x hx)
  refine ⟨y,⟨hy,fun z hz => move_row common d.fixedPre.1 d.fixedPre.2 hx hz
    (mem_filter.mp hy).1 m⟩,?_⟩
  exact fun w hw => uniq w ⟨hw.1,hw.2 _ hx⟩

theorem Cut.post (sp : Spectral A B) (two : B.card%4=2) (τ : Perms p) (σ : Perms q)
    (i : Bool) : ∃! x, x ∈ half d.rows d.rg i ∧ ∀ y ∈ d.cols, d.late τ σ y x := by
  have rev := d.gate.reverse sp (Nat.mul_assoc _ _ _)
  obtain ⟨common,ok⟩ := d.after.data rev sp.symm (sp.2.1 ▸ two : A.card%4=2)
  obtain ⟨y,hy⟩ := (d.gate.rows false).nt
  obtain ⟨x,⟨hx,m⟩,uniq⟩ := unique_match (invTests τ) (invTests σ) y (ok i y hy)
  refine ⟨x,⟨hx,fun z hz => move_row common d.fixedPost.1 d.fixedPost.2 hy hz
    (mem_filter.mp hx).1 m⟩,?_⟩
  exact fun w hw => uniq w ⟨hw.1,hw.2 _ hy⟩

theorem Cut.product (sp : Spectral A B) (two : B.card%4=2)
    {x : ↥A} {y : ↥B} (hx : x.val ∈ d.rows) (hy : y.val ∈ d.cols) :
    y.val ∈ Live h A B l r τ σ x.val ↔
      (∀ z ∈ d.rows, d.early τ σ z y.val) ∧ (∀ w ∈ d.cols, d.late τ σ w x.val) := by
  rw [d.test hx hy]
  constructor
  · rintro ⟨early,late⟩
    have rev := d.gate.reverse sp (Nat.mul_assoc _ _ _)
    exact ⟨fun _ hz => move_row (d.before.data d.gate sp two).1
        d.fixedPre.1 d.fixedPre.2 hx hz hy early,
      fun _ hw => move_row (d.after.data rev sp.symm (by rw [sp.2.1];exact two)).1
        d.fixedPost.1 d.fixedPost.2 hy hw hx late⟩
  · exact fun g => ⟨g.1 _ hx,g.2 _ hy⟩

end OrderFour.History
