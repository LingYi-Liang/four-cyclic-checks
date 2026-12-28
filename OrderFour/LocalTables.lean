import OrderFour.Arithmetic
import Mathlib.Data.Finset.Max

/- Additive tables in Appendices A through D. All sets of letters
are arbitrary types. Line decompositions below are exact identities. -/
set_option autoImplicit false
namespace OrderFour.Tables

variable {I J : Type*}

def Additive (A : I → J → ℤ) : Prop :=
  ∀ i k j l, A i j + A k l = A i l + A k j

def Parallel (A : I → J → ℤ) : Prop :=
  (∀ i k j, A i j = A k j) ∨ ∀ i j l, A i j = A i l

def Varies {D E : Type*} (f : D → E) : Prop := ∃ i j, f i ≠ f j

def Diagonal (A : I → J → ℤ) : Prop :=
  ∃ r : I → Bool, ∃ s : J → Bool, Varies r ∧ Varies s ∧
    ∀ i j, A i j = if r i = s j then (if r i then (1:ℤ) else -1) else 0

variable {A : I → J → ℤ}

/-- A value has a full positive line in at least one direction. -/
theorem Additive.positive (h : Additive A) (nonneg : ∀ i j, 0 ≤ A i j)
    (i : I) (j : J) (pos : 0 < A i j) :
    (∀ k, 0 < A k j) ∨ (∀ l, 0 < A i l) := by
  by_cases p : ∀ k, 0 < A k j
  · exact Or.inl p
  push Not at p
  obtain ⟨k,hk⟩ := p
  right
  intro l
  have := h i k j l
  have := nonneg k l
  omega

theorem Additive.decompose [Fintype I] [Nonempty I] [Nonempty J] (h : Additive A)
    (nonneg : ∀ i j, 0 ≤ A i j) :
    ∃ r : I → ℕ, ∃ s : J → ℕ, ∀ i j, A i j = (r i:ℤ) + s j := by
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fun x => A x j)
    Finset.univ_nonempty
  refine ⟨fun i => (A i j - A k j).toNat,fun l => (A k l).toNat,fun i l => ?_⟩
  dsimp only
  have := hk i (Finset.mem_univ i)
  have := h i k j l
  have := nonneg k l
  omega

private theorem change (h : Additive A) (n : ¬Parallel A) :
    ∃ i k j l, A i j < A k j ∧ A i j < A i l := by
  unfold Parallel at n
  push Not at n
  obtain ⟨⟨i,k,j,hi⟩,⟨x,s,t,hs⟩⟩ := n
  have row : ∃ a b, A a j < A b j := by
    rcases lt_or_gt_of_ne hi with a|a
    · exact ⟨_,_,a⟩
    · exact ⟨_,_,a⟩
  have col : ∃ a b, A x a < A x b := by
    rcases lt_or_gt_of_ne hs with a|a
    · exact ⟨_,_,a⟩
    · exact ⟨_,_,a⟩
  obtain ⟨a,b,r⟩ := row
  obtain ⟨c,d,l⟩ := col
  have := h a b j c
  have := h x a c d
  exact ⟨a,b,c,d,by omega,by omega⟩

theorem Additive.binary (h : Additive A) (val : ∀ i j, A i j = 0 ∨ A i j = 1) :
    Parallel A := by
  by_contra ne
  obtain ⟨i,k,j,l,v,w⟩ := change h ne
  have := h i k j l
  have := val i j
  have := val k l
  omega

theorem Additive.sign (h : Additive A) (val : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    Parallel A ∨ Diagonal A := by
  by_cases ne : Parallel A
  · exact Or.inl ne
  obtain ⟨i,k,j,l,v,w⟩ := change h ne
  have base := h i k j l
  have := val i j
  have := val k l
  have row (x) : A x j = -1 ∨ A x j = 0 := by
    have := h i x j l
    have := val x j
    have := val x l
    omega
  have col (y) : A i y = -1 ∨ A i y = 0 := by
    have := h i k j y
    have := val i y
    have := val k y
    omega
  right
  refine ⟨fun x => decide (A x j = 0),fun y => decide (A i y = 0),
    ⟨i,k,?_⟩,⟨j,l,?_⟩,fun x y => ?_⟩
  · simp only [show A i j = -1 by omega,show A k j = 0 by omega]
    decide
  · simp only [show A i j = -1 by omega,show A i l = 0 by omega]
    decide
  · have := h i x j y
    rcases row x with hx|hx <;> rcases col y with hy|hy <;>
      simp [hx,hy] <;> omega

/-- For a binary table even mixed differences suffice to determine
its support as the equality locus of two Boolean functions. -/
theorem parity [Nonempty I] [Nonempty J] (val : ∀ i j, A i j = 0 ∨ A i j = 1)
    (mix : ∀ i k j l, (A i j + A k l)%2 = (A i l + A k j)%2) :
    ∃ r : I → Bool, ∃ s : J → Bool, ∀ i j, A i j = 1 ↔ r i = s j := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  refine ⟨fun k => decide (A k j = 1),fun l => decide (A i l = A i j),fun k l => ?_⟩
  simp only [decide_eq_decide]
  have := val i j
  have := val k l
  have := val k j
  have := val i l
  have := mix i k j l
  omega

end OrderFour.Tables
