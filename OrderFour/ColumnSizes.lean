import OrderFour.PartitionProcess
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {S U V Z : Finset (Place N)}
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {i : Fin p}
variable {ρ : ZMod N →+* ZMod (q^b)} {k : Fin b}
variable {f g : ZMod N → Bool}
variable (env : Setting p q a b M A B)

def Sized (p q r s m : ℕ) :=
  ∃ u ≤ r, ∃ v ≤ s, m=p^u*q^v ∨ m=2*(p^u*q^v)

def Sizes (p q : ℕ) (S : Finset (Place N)) :=
  ∀ x ∈ S, Sized p q x.row.l x.row.r x.col.pts.card

variable {m : ℕ}

omit [NeZero N] [NeZero p] [NeZero q] in
theorem Sized.swap (h : Sized p q r s m) : Sized q p s r m := by
  obtain ⟨i,hi,j,hj,eq⟩ := h
  exact ⟨j,hj,i,hi,by rw [mul_comm (q^j)];exact eq⟩

omit [NeZero N] [NeZero p] [NeZero q] in
theorem sizes_swap : Sizes p q S ↔ Sizes q p (exchange S) := by
  constructor
  · intro h j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact (h _ hi).swap
  exact fun h j hj => (h j.swap (mem_map.mpr ⟨j,hj,rfl⟩)).swap

omit [NeZero N] [NeZero p] [NeZero q] in
theorem Sized.pure (h : Sized p q r s m) (odd : Odd m) :
    ∃ i ≤ r, ∃ j ≤ s, m=p^i*q^j := by
  obtain ⟨i,hi,j,hj,eq⟩ := h
  rw [Nat.odd_iff] at odd
  exact ⟨i,hi,j,hj,by omega⟩

omit [NeZero N] [NeZero p] [NeZero q] in
theorem Sized.even (h : Sized p q r s m) (op : Odd p) (oq : Odd q) (even : 2 ∣ m) :
    ∃ i ≤ r, ∃ j ≤ s, m=2*(p^i*q^j) := by
  obtain ⟨i,hi,j,hj,eq⟩ := h
  have h : Odd (p^i*q^j) := op.pow.mul oq.pow
  rw [Nat.odd_iff] at h
  exact ⟨i,hi,j,hj,by omega⟩

omit [NeZero N] [NeZero p] [NeZero q] in
theorem Sized.grow (h : Sized p q r s m) : Sized p q (r+1) s (p*m) := by
  obtain ⟨i,hi,j,hj,eq⟩ := h
  refine ⟨i+1,by omega,j,hj,?_⟩
  rw [pow_succ',mul_assoc]
  rcases eq with a|a
  · left;rw [a]
  right;rw [a,mul_left_comm]

omit [NeZero p] [NeZero q] in
theorem Bypass.sizes {x y : Place N} (h : Bypass p q a b A B e x y) (old : Sizes p q {x}) :
    Sizes p q {y} := by
  obtain ⟨i,hi,j,hj,eq⟩ := old _ (mem_singleton_self _)
  intro t ht
  rw [mem_singleton.mp ht,h.one,h.same,← h.cols]
  exact ⟨i,by omega,j,hj,eq⟩

omit [NeZero q] in
theorem StripMove.sizes (h : StripMove q b M A B D W R T e π j s v)
    (old : Sizes p q (family (colStrip D W R T π j s v))) :
    Sizes p q (family (rowStrip D W R T π j s v)) := by
  have prev : Sized p q j.rev.val s (part π T j 0).card := old _ (in_family _ 0)
  intro m hm
  obtain ⟨i,rfl⟩ := mem_family.mp hm
  change Sized p q (j.rev.val+1) s T.card
  rw [h.band.width 0]
  exact prev.grow

include env
variable (gate : Gate p q a b M A B D W e f g r s u v)
include gate

omit [NeZero p] [NeZero q] in
theorem Gate.double_size (old : Sizes p q (family (colGate D W g r s u v))) :
    Sizes p q (family (rowGate D W f r s u v)) := by
  have prev : Sized p q r s (half W g false).card := old _ (in_family _ false)
  obtain ⟨i,l,j,h,eq⟩ := prev.pure (odd_half gate.step env.two false)
  intro m hm
  obtain ⟨k,rfl⟩ := mem_family.mp hm
  exact ⟨i,l,j,h,Or.inr (((gate.step.reverse env.sp env.eq).equal_card false).trans
    (congrArg (2*·) eq))⟩

omit [NeZero p] [NeZero q] in
theorem Gate.halve_size (old : Sizes p q (family (rowGate D W f r s u v))) :
    Sizes p q (family (colGate D W g r s u v)) := by
  have prev : Sized p q r s W.card := old _ (in_family _ false)
  have even := (gate.step.reverse env.sp env.eq).equal_card
  obtain ⟨i,l,j,h,eq⟩ := prev.even env.op env.oq ⟨_,even false⟩
  intro m hm
  obtain ⟨k,rfl⟩ := mem_family.mp hm
  exact ⟨i,l,j,h,Or.inl (Nat.mul_left_cancel (by decide : 0<2) ((even k).symm.trans eq))⟩

end OrderFour.Process
