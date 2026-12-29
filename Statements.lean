import OrderFour

/- Explicit types checked independently of the names of the proof
   hypotheses. Every statement is for the order and size in this paper. -/
set_option autoImplicit false
namespace OrderFour.Contract
open Tiling Paper

def Full : Prop :=
  ∀ (p q a b : ℕ) [NeZero p] [NeZero q] (h : Primes p q),
    0 < a → 0 < b → FiniteClaim h a b

variable {p q a b : ℕ} [NeZero p] [NeZero q] (h : Primes p q) (ha : 0<a) (hb : 0<b)

include h in
example (X Y : Finset (Cyclic p q a b)) (two : Y.card%4=2) (sp : Spectral X Y) :
    Y.card ∣ 4*p^a*q^b ∧ ∃ u ≤ a, ∃ v ≤ b, Y.card=2*p^u*q^v :=
  ⟨Process.general_divisibility h sp two,Process.general_size h sp two⟩

example (X Y : Finset (Cyclic p q a b)) (two : Y.card%4=2) (sp : Spectral X Y) (e : Bool) :
    Process.ProcessExists h X Y e ∧ Process.ProcessExists h Y X e :=
  Process.both_directions h sp two e

include ha hb

example (Y : Finset (Cyclic p q a b)) (two : Y.card%4=2)
    (range : Y.card < 2*q ∨ 4*p^a*q^b ≤ Y.card*p) :
    ∀ X, Spectral X Y → Conclusion h X Y := fun _ sp => outer h ha hb sp two range

example (Y : Finset (Cyclic p q a b)) (two : Y.card%4=2)
    (range : Y.card < 2*q ∨ 4*p^a*q^b ≤ Y.card*p) :
    ∃ T, T=canonical h Y ∧ ∀ X, Spectral X Y → Tiles X T :=
  ⟨_,rfl,outer_common h ha hb two range⟩

example (Y : Finset (Cyclic p q a b)) (two : Y.card%4=2)
    (range : Y.card < 2*q ∨ 4*p^a*q^b ≤ Y.card*p)
    {Ω : Set ℝ} (hm : MeasurableSet Ω) (bounded : Bornology.IsBounded Ω)
    (vol : MeasureTheory.volume Ω=1)
    (orth : Line.Orthogonal Ω (Line.frequencies (1/Y.card) Y)) :
    Line.Tiling Ω (Line.translates (1/Y.card) (canonical h Y)) :=
  outer_periodic h ha hb two range hm bounded vol orth

example (extra : Remaining h a b) : FiniteClaim h a b ∧ PeriodicClaim h a b :=
  conditional ha hb extra

end OrderFour.Contract

#check OrderFour.Process.general_size
#check OrderFour.Process.partition_process
#check OrderFour.Paper.outer
#check OrderFour.Paper.conditional
#print OrderFour.Paper.Remaining
#print OrderFour.Contract.Full
