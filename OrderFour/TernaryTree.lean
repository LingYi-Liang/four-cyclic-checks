import OrderFour.TransferTernary
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

variable {X : Type*}

/-- The return pass in the ternary coordinate. The mass is an
integer contrast of the colour-zero and colour-two counts over two
chosen q-children. The parity count compares the two specified
q-letters on the column side. -/
structure ReturnTree (X : Type*) where
  remaining : X → ℕ
  mass : X → ℤ
  marked : X → Prop
  gap : X → ℤ
  last : ∀ x, remaining x=0 → marked x → mass x≠0 → gap x%2=0
  step : ∀ x, 0<remaining x →
    ∃ (next : Fin 3 → X) (count : Fin 3 → ℤ) (new : Prop),
      (∀ i, remaining (next i)<remaining x) ∧
      mass x=∑ i, mass (next i) ∧
      (marked x → ∃ i, marked (next i)) ∧
      (new → ∀ i j, mass (next i)=mass (next j)) ∧
      (¬new → ∀ i, i≠0 → count i=0) ∧
      count 0=gap x ∧
      (∀ i, gap (next i)=∑ j, count j) ∧
      (∀ i j, i≠j → marked (next i) → mass (next j)≠0 →
        ∀ k, count k%2=count 0%2)

variable (r : ReturnTree X)

theorem ReturnTree.advance {x} (pos : 0<r.remaining x) (m : r.marked x)
    (ne : r.mass x≠0) (odd : r.gap x%2=1) :
    ∃ y, r.remaining y<r.remaining x ∧ r.marked y ∧ r.mass y≠0 ∧ r.gap y%2=1 := by
  obtain ⟨next,c,added,desc,sum,pass,all,none,first,pool,branches⟩ := r.step x pos
  obtain ⟨i,hi⟩ := pass m
  have some : ∃ j, r.mass (next j)≠0 := by
    by_contra! no
    exact ne (sum.trans (sum_eq_zero fun j _ => no j))
  obtain ⟨j,hj⟩ := some
  have old : c 0%2=1 := first ▸ odd
  refine ⟨next i,desc i,hi,?_,?_⟩
  · by_cases a : added
    · rw [all a i j];exact hj
    by_cases eq : i=j
    · rw [eq];exact hj
    have h := branches i j eq hi hj 1
    rw [none a _ (by decide)] at h
    omega
  rw [pool i]
  by_cases a : added
  · obtain ⟨k,hk⟩ := other_digit (by decide : 1<3) i
    have nk : r.mass (next k)≠0 := by rw [all a k j];exact hj
    have h := branches i k hk.symm hi nk
    rw [Fin.sum_univ_three]
    have := h 1
    have := h 2
    omega
  rw [collected c 0 (none a)]
  exact old

theorem ReturnTree.impossible {x} (m : r.marked x) (ne : r.mass x≠0) (odd : r.gap x%2=1) :
    False := by
  suffices h : ∀ n, ∀ y, r.remaining y=n → r.marked y → r.mass y≠0 → r.gap y%2=1 → False from
    h _ x rfl m ne odd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y eq mark pos parity
    by_cases z : r.remaining y=0
    · have := r.last y z mark pos;omega
    obtain ⟨k,d,b,c,g⟩ := r.advance (by omega : 0<r.remaining y) mark pos parity
    exact ih _ (d.trans_eq eq) k rfl b c g

end OrderFour.Ternary
