import OrderFour

/- Explicit types checked independently of the names of the proof
   hypotheses. Every statement is for the order and size in this paper. -/
set_option autoImplicit false
namespace OrderFour.Contract
open Tiling Paper

def Full : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q] (h : Primes p q),
    0 < a → 0 < b → FiniteClaim h a b

variable {p q a b : ℕ} [NeZero p] [NeZero q] (h : Primes p q)

include h in
example (X Y : Finset (Cyclic p q a b)) (two : Y.card%4=2) (sp : Spectral X Y) :
    Y.card ∣ 4*p^a*q^b ∧ ∃ u ≤ a, ∃ v ≤ b, Y.card=2*p^u*q^v :=
  ⟨Process.general_divisibility h sp two,Process.general_size h sp two⟩

example (X Y : Finset (Cyclic p q a b)) (two : Y.card%4=2) (sp : Spectral X Y) (e : Bool) :
    Process.ProcessExists h X Y e ∧ Process.ProcessExists h Y X e :=
  Process.both_directions h sp two e

/- The unrestricted endpoint type was fixed before the construction.
Removing a hypothesis in this check is not needed. -/
example : Full := @Paper.full

example : FiniteClaim h a b := Paper.finite h
example : PeriodicClaim h a b := Paper.periodic h

example (Y : Finset (Cyclic p q a b)) (two : Y.card%4=2) :
    ∃ T, T=canonical h Y ∧ ∀ X, Spectral X Y → Tiles X T :=
  Paper.fixed_spectrum h Y two

example (X Y : Finset (Cyclic p q a b)) (two : Y.card%4=2) (sp : Spectral X Y) :
    Paper.SelfSeparated h X ∧ Paper.SelfSeparated h Y := Paper.own_digits h sp two

example : Remaining h a b := Paper.construction h
example : Construction h a b := Paper.structured h

open Statement MeasureTheory

/- The second formulation uses explicit exponentials and the ordinary
base-prime digits of the least nonnegative representatives. -/
example (hp : p.Prime) (hq : q.Prime) (odd : 2<p) (lt : p<q)
    (Y : Finset (ZMod (4*p^a*q^b))) (two : Y.card%4=2)
    (ex : ∃ X, FourierPair X Y) :
    (∃ u ≤ a, ∃ v ≤ b, Y.card=2*p^u*q^v) ∧
    Y.card ∣ 4*p^a*q^b ∧ separated p q a b Y ∧
    ∀ X, FourierPair X Y →
      mirrors 2 2 X Y ∧ mirrors p a X Y ∧ mirrors q b X Y ∧
      separated p q a b X ∧ uniqueSums X (digits p q a b Y) :=
  Statement.theorem_one hp hq odd lt Y two ex

example (hp : p.Prime) (hq : q.Prime) (odd : 2<p) (lt : p<q)
    {Ω : Set ℝ} {Γ : Finset ℝ}
    (hm : NullMeasurableSet Ω volume) (bound : Bornology.IsBounded Ω)
    (mass : volume Ω=1) (grid : onGrid (4*p^a*q^b) Γ)
    (two : Γ.card%4=2) (orth : orthogonality Ω Γ) :
    let T := translations Γ.card (digits p q a b (residueSet (4*p^a*q^b) Γ))
    T.Countable ∧ ∀ᵐ x ∂volume, ∃! u : ℝ, u ∈ T ∧ x-u ∈ Ω :=
  Statement.periodic_grid hp hq odd lt hm bound mass grid two orth

include h in
example {u v : ℕ} (hu : u≤a) (hv : v≤b) :
    ∃ X Y : Finset (ZMod (4*p^a*q^b)),
      FourierPair X Y ∧ Y.card=2*p^u*q^v ∧ Y.card%4=2 ∧
        uniqueSums X (digits p q a b Y) :=
  Statement.realised h hu hv

end OrderFour.Contract

#print OrderFour.Contract.Full
#check OrderFour.Paper.full
#check OrderFour.Paper.fixed_spectrum
#check OrderFour.Paper.periodic
#check OrderFour.Statement.theorem_one
#check OrderFour.Statement.periodic_grid
#print axioms OrderFour.Paper.full
#print axioms OrderFour.Statement.theorem_one
#print axioms OrderFour.Statement.periodic_grid
