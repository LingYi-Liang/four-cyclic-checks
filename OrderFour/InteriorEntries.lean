import OrderFour.ResidueTrees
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






variable {t}

variable [Fintype ι] {u : Fin p} {s : Fin q} (c : Corners t i u s)



open Changes

variable (g : ManyColours t i)

variable {L L' : ZMod (index p q j k)} {l n : ι}
structure Joint (t : Interior M A B D e P Q f π ρ j k) (x z : ZMod N) : Prop where
  hx : x ∈ D
  hz : z ∈ D
  left : digitsOf π x j.rev.val≠digitsOf π z j.rev.val
  right : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val

def Present (t : Interior M A B D e P Q f π ρ j k) (L : ZMod (index p q j k)) :=
  ∃ i, sameGroup t.dep j k D i ∧ P i=D ∧ t.key i=L

variable (pair : Joint t x z)
include g
omit [Fintype ι] in
theorem ManyColours.present (u : Fin p) (s : Fin q) :
    Present t (location t i u s) ↔ g.row u=g.col s :=
  ⟨fun ⟨m,_,p,e⟩ => (g.whereWhole u s).mp ⟨m,p,e⟩,g.point u s⟩

omit [Fintype ι] in
theorem ManyColours.width (gm : sameGroup t.dep j k D m) (proper : P m ≠ D) :
    (Q i).card<(Q m).card := by
  have sm := card_lt_card (show P m ⊂ D from
    ⟨gm.2.2,fun h => proper (Subset.antisymm gm.2.2 h)⟩)
  have s := (t.partition.sat i).size.trans (t.partition.sat m).size.symm
  rw [g.full] at s
  by_contra! h
  have lt := Nat.mul_lt_mul_of_pos_right sm (card_pos.mpr (t.partition.sat i).nt)
  exact lt.not_ge (s.le.trans (Nat.mul_le_mul_left _ h))

omit [Fintype ι] in
theorem ManyColours.half (_gm : sameGroup t.dep j k D m)
    (eq : (Q m).card=2*(Q i).card) : D.card=2*(P m).card := by
  have sz := (t.partition.sat i).size.trans (t.partition.sat m).size.symm
  rw [g.full,eq,← mul_assoc,mul_comm (P m).card] at sz
  exact Nat.mul_right_cancel (card_pos.mpr (t.partition.sat i).nt) sz

include pair
theorem ManyColours.full_value (gm : sameGroup t.dep j k D m)
    (full : P m=D) (atL : t.key m=L) :
    t.coeff x z L=((Q i).card:ℤ)*contrast M e x z (f m) := by
  have width := (t.partition.sat m).size.trans (t.partition.sat i).size.symm
  rw [g.full,full] at width
  have val := Nat.mul_left_cancel (card_pos.mpr (show D.Nonempty from ⟨x,pair.hx⟩)) width
  have mx : x ∈ P m := full ▸ pair.hx
  rw [← atL,t.single g.reduced pair.hx pair.left pair.right gm mx,Rect.weight,
    if_pos ⟨mx,show z ∈ P m by rw [full];exact pair.hz⟩,val]
  rfl

theorem ManyColours.off_value (no : ¬Present t L) (nz : t.coeff x z L≠0) :
    ∃ m, sameGroup t.dep j k D m ∧ t.key m=L ∧ x ∈ P m ∧ z ∈ P m ∧ P m≠D ∧
      |t.coeff x z L|=((Q m).card:ℤ) ∧ (Q i).card<(Q m).card := by
  by_cases occ : ∃ m, sameGroup t.dep j k D m ∧ t.key m=L ∧ x ∈ P m ∧ z ∈ P m
  case neg =>
    push Not at occ
    exact (nz (t.absent pair.hx pair.left pair.right _ occ)).elim
  obtain ⟨m,gm,loc,hx,hz⟩ := occ
  have ne : P m≠D := fun p => no ⟨m,gm,p,loc⟩
  refine ⟨m,gm,loc,hx,hz,ne,?_,g.width gm ne⟩
  rw [← loc,t.single g.reduced pair.hx pair.left pair.right gm hx,weight_abs _ _ _ hx hz]

omit [NeZero p] [NeZero q] [Fintype ι] pair g in
theorem paired_eq (a : sameGroup t.dep j k D l) (b : sameGroup t.dep j k D n)
    (notA : P l≠D) (notB : P n≠D) (xl : x ∈ P l) (zl : z ∈ P l)
    (xn : x ∈ P n) (zn : z ∈ P n) (diff : colour t.eq x≠colour t.eq z) : P l=P n := by
  have eq := cover_two xn zn diff (t.proper b notB).2
  apply contained_pair b a notA _ xn zn diff
  intro u hu
  apply (t.saturated_colour a (b.2.2 hu)).mpr
  rcases eq _ hu with h|h
  · rw [h];exact mem_image_of_mem _ xl
  · rw [h];exact mem_image_of_mem _ zl

end OrderFour.Advance
