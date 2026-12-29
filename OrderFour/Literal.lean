import OrderFour.MainTheorem
set_option autoImplicit false
noncomputable section
namespace OrderFour.Statement
open Finset Tiling
open scoped Classical
variable {N p q a b d : ℕ} {X Y : Finset (ZMod N)}


/- A second formulation for checking the meaning of the result.
No process, chart, digit permutation or phase convention enters
these definitions. Digit indices start at zero. -/

def FourierPair (X Y : Finset (ZMod N)) : Prop :=
  X.card=Y.card ∧ ∀ y ∈ Y, ∀ z ∈ Y, y≠z →
    ∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * (x.val:ℂ) *
      ((y.val:ℂ)-(z.val:ℂ)) / N)=0

def zeros (p d : ℕ) (Y : Finset (ZMod N)) : Finset (Fin d) :=
  univ.filter fun i => ∑ y ∈ Y, Complex.exp (2 * Real.pi * Complex.I *
    (y.val:ℂ) / (p:ℂ)^(i.val+1)) = 0

def mirrors (p d : ℕ) (X Y : Finset (ZMod N)) : Prop :=
  (zeros p d Y).card=Y.card.factorization p ∧
  ∀ i : Fin d, i ∈ zeros p d X ↔ i.rev ∈ zeros p d Y

def differs (p d : ℕ) (X : Finset (ZMod N)) (x y : ZMod N) : Prop :=
  ∃ i ∈ zeros p d X, x.val % p^i.val=y.val % p^i.val ∧
    x.val/p^i.val%p≠y.val/p^i.val%p

def separated (p q a b : ℕ) (X : Finset (ZMod N)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x≠y → differs 2 2 X x y ∨ differs p a X x y ∨ differs q b X x y

def fixed (p d : ℕ) (Y : Finset (ZMod N)) (t : ZMod N) : Prop :=
  ∀ i ∈ zeros p d Y, t.val / p^(d-1-i.val) % p=0

def digits [NeZero N] (p q a b : ℕ) (Y : Finset (ZMod N)) : Finset (ZMod N) :=
  univ.filter fun t => fixed 2 2 Y t ∧ fixed p a Y t ∧ fixed q b Y t

def uniqueSums (X T : Finset (ZMod N)) : Prop :=
  ∀ z : ZMod N, ∃! pair : ↥X × ↥T, pair.1.val+pair.2.val=z

theorem characters [NeZero N] (x y z : ZMod N) :
    ZMod.stdAddChar (x*(y-z))=Complex.exp
      (2 * Real.pi * Complex.I * (x.val:ℂ)*((y.val:ℂ)-(z.val:ℂ))/N) := by
  have e : x*(y-z)=((x.val:ℤ)*((y.val:ℤ)-(z.val:ℤ)) : ℤ) := by simp
  rw [e,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem spectral_iff [NeZero N] (two : Y.card%4=2) :
    FourierPair X Y ↔ Spectral X Y := by
  unfold FourierPair Spectral
  simp only [characters]
  exact ⟨fun h => ⟨card_pos.mp (by have := h.1;omega),h⟩,And.right⟩

theorem character_zeros (p d : ℕ) (Y : Finset (ZMod N)) :
    zeros p d Y=Pure.positions p d Y := by
  ext i
  rw [zeros,Pure.positions,mem_filter,mem_filter]
  have value (y : ZMod N) :
      Pure.root (p^(i.val+1)) ^ y.val=Complex.exp
        (2 * Real.pi * Complex.I * (y.val:ℂ)/(p:ℂ)^(i.val+1)) := by
    rw [Pure.root,← Complex.exp_nat_mul,Nat.cast_pow]
    congr 1
    ring
  simp_rw [value]

end OrderFour.Statement
