import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/- Positions in Lean use Fin d, with 0 the least significant digit.
Here we use the actual addition law of a cyclic prime-power coordinate. -/
set_option autoImplicit false
namespace OrderFour.Digits

variable {p n : ℕ} [NeZero p]
abbrev Letters (p : ℕ) {n : ℕ} (S : Finset (Fin n)) := (i : ↥S) → Fin p
abbrev Rest (p : ℕ) {n : ℕ} (S : Finset (Fin n)) := {i : Fin n // i ∉ S} → Fin p

def split (p : ℕ) [NeZero p] (S : Finset (Fin n)) :
    ZMod (p^n) ≃ Letters p S × Rest p S :=
  (ZMod.finEquiv _).symm.toEquiv.trans
    (finFunctionFinEquiv.symm.trans (Equiv.piEquivPiSubtypeProd
      (fun i => i ∈ S) (fun _ => Fin p)))

private theorem value {d : ℕ} [NeZero d] (x : ZMod d) :
    ((ZMod.finEquiv d).symm x).val = x.val := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

def letter (x : ZMod (p^n)) (i : Fin n) : ℕ := x.val / p^i.val % p

theorem split_letter (S : Finset (Fin n)) (x : ZMod (p^n)) (i : ↥S) :
    ((split p S x).1 i).val = letter x i.val := by
  change ((ZMod.finEquiv _).symm x).val / p ^ i.val.val % p = _
  rw [value]
  rfl

/-- A first difference on this axis lies at a selected position. -/
def Hit (S : Finset (Fin n)) (x y : ZMod (p^n)) : Prop :=
  ∃ i : ↥S, x.val ≡ y.val [MOD p ^ i.val.val] ∧ letter x i.val ≠ letter y i.val

theorem hit_ne (S : Finset (Fin n)) {x y : ZMod (p^n)} (h : Hit S x y) :
    (split p S x).1 ≠ (split p S y).1 := by
  obtain ⟨i,_,ne⟩ := h
  intro e
  exact ne (by rw [← split_letter S x i,← split_letter S y i,e])

/-- A common sum transfers agreement of the lower digits to the
other pair, even in the presence of carries or wraparound. -/
theorem noCollision (S : Finset (Fin n)) {x y t z : ZMod (p^n)}
    (h : Hit S x y) (ht : (split p S t).1 = (split p S z).1)
    (eq : x+t = y+z) : False := by
  obtain ⟨i,low,diff⟩ := h
  let d := p ^ i.val.val
  have bound : d*p ∣ p^n := by
    unfold d
    rw [← pow_succ]
    exact Nat.pow_dvd_pow p i.val.isLt
  have sum : x.val+t.val ≡ y.val+z.val [MOD d*p] := by
    apply Nat.ModEq.of_dvd bound
    show (x.val+t.val) % p^n = (y.val+z.val) % p^n
    rw [← ZMod.val_add,← ZMod.val_add,eq]
  have same : t.val ≡ z.val [MOD d] :=
    low.add_left_cancel (sum.of_dvd (Nat.dvd_mul_right d p))
  have next : t.val ≡ z.val [MOD d*p] := by
    show t.val % (d*p) = z.val % (d*p)
    have he : letter t i.val = letter z i.val := by
      rw [← split_letter S t i,← split_letter S z i,ht]
    change t.val / d % p = z.val / d % p at he
    rw [Nat.mod_mul,Nat.mod_mul,show t.val % d = z.val % d from same,he]
  have all : x.val % (d*p) = y.val % (d*p) := next.add_right_cancel sum
  apply diff
  change x.val / d % p = y.val / d % p
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,all]

variable {G A B : Type*} [Fintype G] [DecidableEq A] [Zero A]

/-- A digit complement fixes the first (selected) part of a chart. -/
def zeroPart (C : G ≃ A × B) : Finset G :=
  Finset.univ.filter (fun x => (C x).1 = 0)

theorem memZero (C : G ≃ A × B) (x : G) : x ∈ zeroPart C ↔ (C x).1 = 0 := by
  simp [zeroPart]

def zeroEquiv (C : G ≃ A × B) : ↥(zeroPart C) ≃ B where
  toFun x := (C x.val).2
  invFun b := ⟨C.symm (0,b),by simp [memZero]⟩
  left_inv := by
    intro x
    apply Subtype.ext
    change C.symm (0,(C x.val).2) = x.val
    rw [← (memZero C x.val).mp x.property]
    exact C.symm_apply_apply _
  right_inv := by intro b; simp

theorem size [Fintype A] [Fintype B] (C : G ≃ A × B) : Fintype.card A * (zeroPart C).card = Fintype.card G := by
  have h := Fintype.card_congr (zeroEquiv C)
  rw [Fintype.card_coe] at h
  rw [h, Fintype.card_congr C, Fintype.card_prod]

end OrderFour.Digits
