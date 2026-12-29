import OrderFour.LocalLine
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
variable [Fintype ι]

structure Witness (t : Interior M A B D e P Q f π ρ j k) (i : ι) (x z : ZMod N) : Prop where
  group : sameGroup t.dep j k D i
  hx : x ∈ P i
  hz : z ∈ P i
  l : digitsOf π x j.rev.val≠digitsOf π z j.rev.val
  r : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val
  colours : ∀ w ∈ P i, colour t.eq w=colour t.eq x ∨ colour t.eq w=colour t.eq z

variable {t} (v : Witness t i x z)
include v

omit [Fintype ι] in
theorem Witness.contained (gm : sameGroup t.dep j k D m) (hx : x ∈ P m) (hz : z ∈ P m) :
    P i ⊆ P m := by
  intro y hy
  apply (t.saturated_colour gm (v.group.2.2 hy)).mpr
  rcases v.colours y hy with a|a
  · rw [a];exact mem_image_of_mem _ hx
  · rw [a];exact mem_image_of_mem _ hz

theorem Witness.pos (red : t.Reduced) :
    |t.coeff x z (t.key i)|=((Q i).card:ℤ) := by
  rw [t.single red (v.group.2.2 v.hx) v.l v.r v.group v.hx]
  exact weight_abs _ _ _ v.hx v.hz

theorem Witness.find (red : t.Reduced) {w : ZMod (index p q j k)}
    (nz : t.coeff x z w ≠ 0) :
    ∃ m, sameGroup t.dep j k D m ∧ t.key m=w ∧ P i ⊆ P m ∧
      |t.coeff x z w|=((Q m).card:ℤ) := by
  by_cases occurs : ∃ m, sameGroup t.dep j k D m ∧ t.key m=w ∧ x ∈ P m ∧ z ∈ P m
  · obtain ⟨m,g,h,hx,hz⟩ := occurs
    refine ⟨m,g,h,v.contained g hx hz,?_⟩
    rw [← h,t.single red (v.group.2.2 v.hx) v.l v.r g hx]
    exact weight_abs _ _ _ hx hz
  push Not at occurs
  exact (nz (t.absent (v.group.2.2 v.hx) v.l v.r w occurs)).elim

def matchedSet (_t : Interior M A B D e P Q f π ρ j k) (i : ι) (x z : ZMod N) :=
  B.filter fun y => colourSign M e x y*colourSign M e z y =
    colourSign M e x (f i)*colourSign M e z (f i)

omit [Fintype ι] in
theorem Witness.compatible : RankOne (vertical M e) (P i) (matchedSet t i x z) :=
  selected_profile t.eq t.odd e v.colours (fun _ hy => (mem_filter.mp hy).2)

theorem Witness.copy (red : t.Reduced) (m : ι) (g : sameGroup t.dep j k D m)
    (le : P i ⊆ P m) (w : t.coeff x z (t.key m) = t.coeff x z (t.key i)) :
    P m=P i ∧ Q m ⊆ matchedSet t i x z := by
  have m1 := le v.hx
  have m2 := le v.hz
  have rel := w
  rw [t.single red (v.group.2.2 v.hx) v.l v.r g m1,
    t.single red (v.group.2.2 v.hx) v.l v.r v.group v.hx] at rel
  have size : (Q m).card=(Q i).card := by
    have eq := congrArg (fun u : ℤ => |u|) rel
    rw [weight_abs _ _ _ m1 m2,weight_abs _ _ _ v.hx v.hz] at eq
    omega
  have rows := (t.partition.sat m).size.trans (t.partition.sat i).size.symm
  rw [size] at rows
  have pos := card_pos.mpr (t.partition.sat i).nt
  have e1 := Nat.mul_right_cancel pos rows
  refine ⟨(eq_of_subset_of_card_le le e1.le).symm,?_⟩
  intro y hy
  refine mem_filter.mpr ⟨(t.partition.sat m).cols hy,?_⟩
  have profile := (vertical_cross t.eq t.odd e x z y (f m)).mp
    (t.relative g x m1 z m2 y hy _ (t.repr m))
  rw [Rect.weight,Rect.weight,if_pos ⟨m1,m2⟩,if_pos ⟨v.hx,v.hz⟩,size] at rel
  exact profile.trans (mul_left_cancel₀ (Int.natCast_ne_zero.mpr pos.ne') rel)

end OrderFour.Advance
