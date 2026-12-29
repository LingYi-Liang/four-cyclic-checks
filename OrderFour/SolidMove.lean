import OrderFour.LineThrough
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
include t

omit t [Fintype ι] in
/-- A physical move on a specified support, before any binary
rearrangements. -/
def Move (M : ℕ) (A B D : Finset (ZMod N)) (e : Bool)
    (P Q : ι → Finset (ZMod N)) (i : ι)
    (π : ZMod N →+* ZMod (p^a)) (ρ : ZMod N →+* ZMod (q^b)) (j : Fin a) (k : Fin b) :=
  (∃ u, ∀ x ∈ P i, digitsOf π x j.rev.val=u) ∨
  (∃ v, ∀ x ∈ P i, digitsOf ρ x k.rev.val=v) ∨
  HasLine M q b A B D (P i) e P Q i π j ∨ HasLine M p a A B D (P i) e P Q i ρ k

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem Interior.marked {s : ℕ} [NeZero s] (gi : sameGroup t.dep j k D i)
    (same : ∀ x ∈ D, ∀ z ∈ D, colour t.eq x=colour t.eq z)
    (hit : ∀ u : Fin s, ∃ m, sameGroup t.dep j k D m ∧
      t.key m=t.key i+u.val • (↑(index p q j k/s):ZMod (index p q j k))) :
    ∀ u : Fin s, ∃ m, P m=P i ∧ (u=0 → m=i) ∧
      (∀ y ∈ Q m, (y.val:ZMod (index p q j k))=t.key i+
        u.val • (↑(index p q j k/s):ZMod (index p q j k))) := by
  intro u
  by_cases h : u=0
  · refine ⟨i,rfl,fun _ => rfl,fun y hy => ?_⟩
    simpa only [h,Fin.val_zero,zero_smul,add_zero] using t.address gi hy
  obtain ⟨m,g,eq⟩ := hit u
  exact ⟨m,(t.solid same g).trans (t.solid same gi).symm,fun a => (h a).elim,
    fun _ hy => (t.address g hy).trans eq⟩

theorem Interior.solid_move (gi : sameGroup t.dep j k D i)
    (same : ∀ x ∈ D, ∀ z ∈ D, colour t.eq x=colour t.eq z) :
    Move M A B D e P Q i π ρ j k := by
  let n := index p q j k
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  let l := fun x => digitsOf π x j.rev.val
  let r := fun x => digitsOf ρ x k.rev.val
  obtain ⟨x,hx⟩ := (t.partition.sat i).nr
  by_cases p0 : ∀ y ∈ P i, l y=l x
  · exact Or.inl ⟨_,p0⟩
  by_cases q0 : ∀ z ∈ P i, r z=r x
  · exact Or.inr (Or.inl ⟨_,q0⟩)
  push Not at p0 q0
  obtain ⟨y,hy,d⟩ := p0
  obtain ⟨w,hw,v⟩ := q0
  obtain ⟨u,hu,z,hz,le,re⟩ := cross_pair l r y x w x hy hx hw hx d v
  have sg : RankOne (vertical M e) (P i) B :=
    one_rank t.eq t.odd (fun _ ha _ hb => same _ (gi.2.2 ha) _ (gi.2.2 hb))
  right;right
  rcases t.find_line gi same (gi.2.2 hu) (gi.2.2 hz) le re with a|b
  · left
    refine take_line (m:=k.val+1) t.hp t.cop (n:=n) rfl π gi.2.2 ?_ ?_
      t.repr t.partition.sat (t.marked gi same a) sg
    · intro y hy z hz
      exact common_prefix π t.first j.rev.isLt.le (t.parent (gi.2.2 hy) (gi.2.2 hz)).1
    · intro y hy z hz
      exact (t.parent (gi.2.2 hy) (gi.2.2 hz)).2.before (by rw [Fin.val_rev])
  · right
    refine take_line (m:=j.val+1) t.hq t.cop.symm (n:=n) (mul_comm _ _) ρ gi.2.2 ?_ ?_
      t.repr t.partition.sat (t.marked gi same b) sg
    · intro y hy z hz
      exact common_prefix ρ t.second k.rev.isLt.le (t.parent (gi.2.2 hy) (gi.2.2 hz)).2
    · intro y hy z hz
      exact (t.parent (gi.2.2 hy) (gi.2.2 hz)).1.before (by rw [Fin.val_rev])

end OrderFour.Advance
