import OrderFour.AxisOnly

/- Phase cancellations in the actual finite cyclic group. Single-axis
cancellations are discharged by a cofactor, even when ignored components
contribute nontrivial constant phases. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour
open Tiling Finset
variable {N p q a b : ℕ} [NeZero p] [NeZero q]

def VariesBeyond (m : ℕ) (B : Finset (ZMod N)) (d : ZMod N) :=
  ∃ y ∈ B, ∃ z ∈ B, m • ((y-z)*d) ≠ 0

def Mixed (B : Finset (Cyclic p q a b)) (d : Cyclic p q a b) :=
  VariesBeyond 4 B d ∧ VariesBeyond (p^a) B d ∧ VariesBeyond (q^b) B d

def IsolatedZero (B : Finset (Cyclic p q a b)) (d : Cyclic p q a b) :=
  mask B ((p^a*q^b) • d) = 0 ∨ mask B ((4*q^b) • d) = 0 ∨ mask B ((4*p^a) • d) = 0

variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}

theorem single_axis (h : Primes p q) (hb : B.Nonempty) {d : Cyclic p q a b}
    (zero : mask B d = 0) (n : ¬Mixed B d) : IsolatedZero B d := by
  unfold Mixed VariesBeyond at n
  push Not at n
  by_cases e : VariesBeyond 4 B d
  · by_cases f : VariesBeyond (p^a) B d
    · have cq : Nat.Coprime (q^b) (4*p^a) :=
        (h.cq.symm.pow b 2).mul_right (h.pq.symm.pow b a)
      exact Or.inr (Or.inr (strip_constant (Nat.mul_comm _ _) cq hb zero (n e f)))
    · unfold VariesBeyond at f
      push Not at f
      have cp : Nat.Coprime (p^a) (4*q^b) :=
        (h.cp.symm.pow a 2).mul_right (h.pq.pow a b)
      exact Or.inr (Or.inl (strip_constant (by ring) cp hb zero f))
  · unfold VariesBeyond at e
    push Not at e
    have ct : Nat.Coprime 4 (p^a*q^b) := (h.cp.pow 2 a).mul_right (h.cq.pow 2 b)
    exact Or.inl (strip_constant (Nat.mul_assoc _ _ _) ct hb zero e)

omit [NeZero p] [NeZero q] in
theorem mixed_order {B : Finset (Cyclic p q a b)} {d : Cyclic p q a b}
    (u : Mixed B d) : ¬addOrderOf d ∣ 4 ∧ ¬addOrderOf d ∣ p^a ∧ ¬addOrderOf d ∣ q^b := by
  have aux (n : ℕ) (hc : VariesBeyond n B d) : ¬addOrderOf d ∣ n := by
    obtain ⟨x,_,y,_,ne⟩ := hc
    intro hd
    apply ne
    have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
    rw [nsmul_eq_mul,mul_left_comm,← nsmul_eq_mul,hz,mul_zero]
  exact ⟨aux _ u.1,aux _ u.2.1,aux _ u.2.2⟩

/-- The remaining implication deals only with mixed cancellations
for sets of cardinality at least six. -/
def MixedCase (p q a b : ℕ) [NeZero p] [NeZero q] : Prop :=
  ∀ A B : Finset (Cyclic p q a b), Spectral A B → B.card % 4 = 2 → 6 ≤ B.card →
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Mixed B (x-y) → IsolatedZero B (x-y)

theorem MixedCase.first (h : Primes p q) (mc : MixedCase p q a b) :
    FirstDifference h a b := by
  intro A B sp two
  by_cases small : B.card = 2
  · exact size_two_hit h sp small
  refine Strip.hits h ?_ sp.symm.1
  intro x hx y hy ne
  by_cases u : Mixed B (x-y)
  · exact mc A B sp two (by omega) x hx y hy ne u
  · exact single_axis h sp.symm.1 (sp.symm.2.2 x hx y hy ne) u

end OrderFour
