import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- The small integer table in Lemma 3.2. This calculation uses
primality only to supply coprimality and the lower bound on the larger prime. -/
set_option autoImplicit false
namespace OrderFour.Grid
open Finset

theorem uniform {p q k m n : ℕ}
    (hp : 0 < p) (hq : 0 < q) (cop : m.Coprime n) (size : 2 * (k*p) < m*n)
    (A : Fin p → Fin q → ℕ)
    (row : ∀ i, (∑ j, A i j) = k * q)
    (col : ∀ j, (∑ i, A i j) = k * p)
    (inRow : ∀ i j l, A i j ≡ A i l [MOD n])
    (inCol : ∀ j i h, A i j ≡ A h j [MOD m]) :
    ∀ i j, A i j = k := by
  have bound (i : Fin p) (j : Fin q) : A i j ≤ k * p := by
    rw [← col j]
    exact single_le_sum (f := fun h => A h j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have small (i h : Fin p) (j l : Fin q) : A i j + A h l < m * n := by
    have hi := bound i j
    have hh := bound h l
    omega
  have mixed (i h : Fin p) (j l : Fin q) :
      A i j + A h l = A i l + A h j := by
    have c : A i j + A h l ≡ A i l + A h j [MOD m] := by
      rw [add_comm (A i l)]
      exact (inCol j i h).add (inCol l h i)
    have r : A i j + A h l ≡ A i l + A h j [MOD n] :=
      (inRow i j l).add (inRow h l j)
    exact ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨c,r⟩).eq_of_lt_of_lt
      (small i h j l) (small i h l j)
  have eq (i : Fin p) (j l : Fin q) : A i j = A i l := by
    have hs : (∑ h, (A i j + A h l)) = ∑ h, (A i l + A h j) :=
      sum_congr rfl fun h _ => mixed i h j l
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        col] at hs
    exact Nat.mul_left_cancel hp (Nat.add_right_cancel hs)
  intro i j
  have t : (∑ _ : Fin q, A i j) = k * q :=
    (sum_congr rfl fun l _ => eq i j l).trans (row i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at t
  rw [mul_comm k] at t
  exact Nat.mul_left_cancel hq t

/-- Raw counts in the crossing step. The powers need not be divided
out before applying the congruences. -/
theorem crossing {p q k : ℕ}
    (hp : 0 < p) (hq : 4 < q) (cop : p.Coprime q) (hk : k ≤ 2)
    (u v : ℕ) (A : Fin p → Fin q → ℕ)
    (row : ∀ i, (∑ j, A i j) = k * p^u * q^(v+1))
    (col : ∀ j, (∑ i, A i j) = k * p^(u+1) * q^v)
    (inRow : ∀ i j l, A i j ≡ A i l [MOD q^(v+1)])
    (inCol : ∀ j i h, A i j ≡ A h j [MOD p^(u+1)]) :
    ∀ i j, A i j = k * p^u * q^v := by
  have hq' : 0 < q := by omega
  have pos : 0 < p^u * q^v * p :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hq')) hp
  have bound : 2 * (k * p^u * q^v * p) < p^(u+1) * q^(v+1) := by
    have h : 2*k < q := by omega
    have hs := Nat.mul_lt_mul_of_pos_left h pos
    rw [pow_succ, pow_succ]
    convert hs using 1 <;> ring
  apply uniform hp hq' (cop.pow (u+1) (v+1)) bound A
  · intro i
    rw [row, pow_succ, ← mul_assoc]
  · intro j
    rw [col, pow_succ]
    ring
  · exact inRow
  · exact inCol

/-- Averaging conditional one-axis counts only uses a factor
coprime to the prime power in the congruence. -/
theorem recover {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (n d x y : ℕ) (cop : n.Coprime d) (ha : ∑ i ∈ s, a i = d*x)
    (hb : ∑ i ∈ s, b i = d*y) (hc : ∀ i ∈ s, a i ≡ b i [MOD n]) :
    x ≡ y [MOD n] := by
  have aux : ∀ t : Finset ι, (∀ i ∈ t, a i ≡ b i [MOD n]) →
      ∑ i ∈ t, a i ≡ ∑ i ∈ t, b i [MOD n] := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => intro; exact Nat.ModEq.refl _
    | @insert i t hi ih =>
      intro h
      rw [sum_insert hi, sum_insert hi]
      exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
  apply Nat.ModEq.cancel_left_of_coprime cop
  rw [← ha, ← hb]
  exact aux s hc

end OrderFour.Grid
