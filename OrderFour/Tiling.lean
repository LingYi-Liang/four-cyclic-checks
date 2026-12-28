import OrderFour.Digits

/- The last step of the paper in the native cyclic group. The
reflected masks, the size of X and first-difference hits are inputs.
There are no assumptions on the size or disjointness of the complement. -/
set_option autoImplicit false
namespace OrderFour.Tiling
open Digits

variable {p q a b : ℕ} [NeZero p] [NeZero q]

abbrev Cyclic (p q a b : ℕ) := ZMod (4*p^a*q^b)
abbrev Space (p q a b : ℕ) := (ZMod (2^2) × ZMod (p^a)) × ZMod (q^b)

def crt (h : Nat.Coprime 4 (p^a)) (k : Nat.Coprime (4*p^a) (q^b)) :
    Cyclic p q a b ≃+* Space p q a b :=
  (ZMod.chineseRemainder k).trans
    ((ZMod.chineseRemainder h).prodCongr (RingEquiv.refl _))

variable (c : Cyclic p q a b ≃+* Space p q a b)
variable (S : Finset (Fin 2)) (T : Finset (Fin a)) (U : Finset (Fin b))

def chart : Cyclic p q a b ≃
    ((Letters 2 S × Letters p T) × Letters q U) × ((Rest 2 S × Rest p T) × Rest q U) :=
  c.toEquiv.trans (((((split 2 S).prodCongr (split p T)).trans
     (Equiv.prodProdProdComm _ _ _ _)).prodCongr (split q U)).trans
       (Equiv.prodProdProdComm _ _ _ _))

def complement : Finset (Cyclic p q a b) := zeroPart (chart c S T U)

def separates (x y : Cyclic p q a b) : Prop :=
  Hit S (c x).1.1 (c y).1.1 ∨ Hit T (c x).1.2 (c y).1.2 ∨ Hit U (c x).2 (c y).2

def count : ℕ := 2^S.card * p^T.card * q^U.card

theorem coverage : count (p:=p) (q:=q) S T U * (complement c S T U).card =
    4 * p^a * q^b := by
  have h := size (chart c S T U)
  simp only [Cyclic, Letters,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,ZMod.card] at h
  exact h

theorem collision {x y t z : Cyclic p q a b}
    (h : separates c S T U x y)
    (ht : t ∈ complement c S T U) (hz : z ∈ complement c S T U)
    (eq : x+t = y+z) : False := by
  have e := ((memZero (chart c S T U) t).mp ht).trans
    ((memZero (chart c S T U) z).mp hz).symm
  have v := congrArg c eq
  rw [map_add,map_add] at v
  rcases h with l|r|s
  · exact noCollision S l (congrArg (fun w => w.1.1) e) (congrArg (fun w => w.1.1) v)
  · exact noCollision T r (congrArg (fun w => w.1.2) e) (congrArg (fun w => w.1.2) v)
  · exact noCollision U s (congrArg Prod.snd e) (congrArg Prod.snd v)

def sumMap (X : Finset (Cyclic p q a b)) (z : ↥X × ↥(complement c S T U)) :
    Cyclic p q a b := z.1.val + z.2.val

/-- All partners of the correct size, with these same masks, use
a single set of translates. In particular the complement has no
dependence on the partner X. -/
theorem common (X : Finset (Cyclic p q a b))
    (card : X.card = count (p:=p) (q:=q) S T U)
    (diff : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → separates c S T U x y) :
    Function.Bijective (sumMap c S T U X) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y e
    have he : x.1.val = y.1.val := by
      by_contra bad
      exact collision c S T U (diff _ x.1.property _ y.1.property bad) x.2.property
        y.2.property e
    unfold sumMap at e
    rw [he] at e
    exact Prod.ext (Subtype.ext he) (Subtype.ext (add_left_cancel e))
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,card,ZMod.card]
    exact coverage c S T U

end OrderFour.Tiling
