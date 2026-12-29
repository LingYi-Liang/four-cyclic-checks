import OrderFour.ProperCase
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

variable [Fintype ι] {u : Fin p} {s : Fin q}

def inBlock (t : Interior M A B D e P Q f π ρ j k) (i : ι) (x : ZMod N) :=
  patch t.eq (P i) (colour t.eq x)

structure Corners (t : Interior M A B D e P Q f π ρ j k) (i : ι) (u : Fin p) (s : Fin q) : Prop where
  red : t.Reduced
  group : sameGroup t.dep j k D i
  proper : P i≠D
  none : noWhole t i
  left : u≠0
  right : s≠0
  far : ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧ P m=P i
  missP : ∀ m, sameGroup t.dep j k D m → t.key m=location t i u 0 → P m≠P i
  missQ : ∀ m, sameGroup t.dep j k D m → t.key m=location t i 0 s → P m≠P i

variable (c : Corners t i u s)

theorem OppositeBlocks.corners (g : OppositeBlocks t i) (red : t.Reduced) :
    ∃ u s, Corners t i u s := by
  have origin : g.H 0 0 ≠ 0 := by
    intro h
    have w := g.scale 0 0
    rw [h,mul_zero] at w
    exact g.data.positive red (by simpa [panel,orbit] using w)
  obtain ⟨a,b,va,vb,F⟩ := g.diag
  have match0 : a 0=b 0 := by
    by_contra no
    exact origin (by rw [F,if_neg no])
  obtain ⟨u,hu⟩ := onto_bool va (!(a 0))
  obtain ⟨s,hs⟩ := onto_bool vb (!(b 0))
  have nu : u≠0 := by rintro rfl;simp at hu
  have ns : s≠0 := by rintro rfl;simp at hs
  have miss (y : Fin p) (w : Fin q) (ne : a y≠b w)
      (m) (gm : sameGroup t.dep j k D m) (eq : t.key m=location t i y w) :
      P m≠P i := by
    intro pi
    have pos := (g.data.at_same gm pi).positive red
    rw [eq] at pos
    exact pos ((g.scale y w).trans (by rw [F,if_neg ne,mul_zero]))
  have nz : panel t i g.x g.z u s≠0 := by
    rw [g.scale,F,if_pos (show a u=b s by rw [hu,hs,match0])]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr (card_pos.mpr (t.partition.sat i).nt).ne')
      (by split <;> norm_num)
  exact ⟨u,s,red,g.data.group,g.proper,g.none,nu,ns,g.data.locate red g.fixed nz,
    miss u 0 (by rw [hu,match0];simp),miss 0 s (by rw [hs,match0];simp)⟩

include c

theorem Corners.sum (hx : x ∈ P i) (hz : z ∈ P i)
    (l : digitsOf π x j.rev.val≠digitsOf π z j.rev.val)
    (r : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val)
    (same : colour t.eq x=colour t.eq z) :
    panel t i x z u 0 + panel t i x z 0 s=2*((Q i).card:ℤ) := by
  obtain ⟨m,gm,loc,pi⟩ := c.far
  have dx := c.group.2.2 hx
  have dz := c.group.2.2 hz
  have total : Additive (panel t i x z) := t.additive dx dz l r _
  have n := (t.partition.sat m).size.trans (t.partition.sat i).size.symm
  rw [pi] at n
  have size := Nat.mul_left_cancel (card_pos.mpr (t.partition.sat i).nr) n
  have first : panel t i x z 0 0=((Q i).card:ℤ) := by
    simp only [panel,orbit,Fin.val_zero,zero_smul,add_zero]
    rw [t.single c.red dx l r c.group hx,same_weight t hx hz same]
  have last : panel t i x z u s=((Q i).card:ℤ) := by
    have mx : x ∈ P m := by rw [pi];exact hx
    have mz : z ∈ P m := by rw [pi];exact hz
    change t.coeff x z (location t i u s)=_
    rw [← loc,t.single c.red dx l r gm mx,same_weight t mx mz same,size]
  rw [← total u 0 s 0,first,last,two_mul]

omit c in
theorem proper_entry (red : t.Reduced) (free : noWhole t i)
    (dx : x ∈ D) (l : digitsOf π x j.rev.val≠digitsOf π z j.rev.val)
    (r : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val)
    (same : colour t.eq x=colour t.eq z) (u : Fin p) (s : Fin q) :
    panel t i x z u s=0 ∨
    ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧ x ∈ P m ∧
      panel t i x z u s=((Q m).card:ℤ) ∧ (Q m).card%4=2 := by
  by_cases yes : ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧ x ∈ P m ∧ z ∈ P m
  case neg =>
    push Not at yes
    exact Or.inl (t.absent dx l r _ yes)
  obtain ⟨m,gm,eq,mx,mz⟩ := yes
  refine Or.inr ⟨m,gm,eq,mx,?_,?_⟩
  · change t.coeff x z (location t i u s)=_
    rw [← eq,t.single red dx l r gm mx,same_weight t mx mz same]
  have odd := (t.proper gm (free _ gm u s eq)).1
  have val := t.two
  rw [← (t.partition.sat m).size,Nat.mul_mod] at val
  rcases show (P m).card%4=1 ∨ (P m).card%4=3 by omega with a|a <;> rw [a] at val <;> omega

end OrderFour.Advance
