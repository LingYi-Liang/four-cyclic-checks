import OrderFour.Adjacent
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}


variable (t : Interior M A B D e P Q f π ρ j k)




structure Quiet (t : Interior M A B D e P Q f π ρ j k) (i : ι) (x z y : ZMod N) : Prop where
  group : sameGroup t.dep j k D i
  full : P i=D
  hx : x ∈ D
  hz : z ∈ D
  hy : y ∈ D
  like : colour t.eq x=colour t.eq z
  diff : colour t.eq x ≠ colour t.eq y
  covers : ∀ w ∈ D, colour t.eq w=colour t.eq x ∨ colour t.eq w=colour t.eq y
  left : digitsOf π x j.rev.val≠digitsOf π z j.rev.val
  right : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val
  fixed : ∀ a ∈ D, ∀ b ∈ D, colour t.eq a≠colour t.eq b →
    digitsOf π a j.rev.val=digitsOf π b j.rev.val ∨ digitsOf ρ a k.rev.val=digitsOf ρ b k.rev.val

variable {t} (v : Quiet t i x z y)

abbrev colourClass (t : Interior M A B D e P Q f π ρ j k) (x : ZMod N) := patch t.eq D (colour t.eq x)
include v

theorem Quiet.left_mem : x ∈ colourClass t x := mem_filter.mpr ⟨v.hx,rfl⟩

theorem Quiet.other_mem : y ∈ D \ colourClass t x :=
  mem_sdiff.mpr ⟨v.hy,fun h => v.diff (mem_filter.mp h).2.symm⟩

theorem Quiet.class_of (hw : w ∈ D \ colourClass t x) : colour t.eq w=colour t.eq y :=
  (v.covers _ (mem_sdiff.mp hw).1).resolve_left fun e =>
    (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,e⟩)

theorem Quiet.partition (gm : sameGroup t.dep j k D m) (mem : x ∈ P m) :
    P m=D ∨ P m=colourClass t x := by
  by_cases ym : y ∈ P m
  · left
    refine Subset.antisymm gm.2.2 fun a ha => (t.saturated_colour gm ha).mpr ?_
    rcases v.covers a ha with h|h
    · rw [h];exact mem_image_of_mem _ mem
    · rw [h];exact mem_image_of_mem _ ym
  right
  ext a
  constructor
  · intro ma
    refine mem_filter.mpr ⟨gm.2.2 ma,(v.covers _ (gm.2.2 ma)).resolve_right ?_⟩
    intro eq
    exact ym ((t.saturated_colour gm v.hy).mpr (by rw [← eq];exact mem_image_of_mem _ ma))
  intro ha
  apply (t.saturated_colour gm (mem_filter.mp ha).1).mpr
  rw [(mem_filter.mp ha).2]
  exact mem_image_of_mem _ mem

theorem Quiet.no_pair (a) (ha : a ∈ colourClass t x) (b) (hb : b ∈ D \ colourClass t x) :
    digitsOf π a j.rev.val=digitsOf π b j.rev.val ∨
      digitsOf ρ a k.rev.val=digitsOf ρ b k.rev.val := by
  apply v.fixed _ (mem_filter.mp ha).1 _ (mem_sdiff.mp hb).1
  rw [(mem_filter.mp ha).2,v.class_of hb]
  exact v.diff

theorem Quiet.no_two_uniform (hp : 2<p) (hq : 2<q)
    (bp : Balanced (colourClass t x) (fun a => digitsOf π a j.rev.val))
    (bq : Balanced (colourClass t x) (fun a => digitsOf ρ a k.rev.val)) : False := by
  let C := colourClass t x
  let r := fun a => digitsOf π a j.rev.val
  let s := fun a => digitsOf ρ a k.rev.val
  let L := C.filter fun a => r a=r y
  let R := C.filter fun a => s a=s y
  have sub : C ⊆ L ∪ R := by
    intro a ha
    exact mem_union.mpr ((v.no_pair a ha y v.other_mem).imp
      (fun m => mem_filter.mpr ⟨ha,m⟩) (fun m => mem_filter.mpr ⟨ha,m⟩))
  have l : 3*L.card≤C.card := le_trans (Nat.mul_le_mul_right _ hp) (bp.copies (r y)).ge
  have rr : 3*R.card≤C.card := le_trans (Nat.mul_le_mul_right _ hq) (bq.copies (s y)).ge
  have non := card_pos.mpr (show C.Nonempty from ⟨x,v.left_mem⟩)
  have mass := (card_le_card sub).trans (card_union_le L R)
  omega

end OrderFour.Advance
