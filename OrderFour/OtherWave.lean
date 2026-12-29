import OrderFour.CrossFork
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
open Changes
variable (g : ManyColours t i)

variable {L H : ZMod (index p q j k)} {l n o : ι} {g : ManyColours t i}
variable {p' q' : ℕ} {α : ZMod N → Fin p'} {β : ZMod N → Fin q'}
variable {x' z' : ZMod N}
variable (c : EmptyComparison g l n L H)

omit [Fintype ι] in
theorem HalfWave.mate (w0 : HalfWave t m L x z) (red : t.Reduced)
    (b : HalfWave t o L x' z') (ne : x' ∉ P m) : P o=D \ P m ∧ Q o=Q m := by
  have h := b.pos.trans w0.pos.symm
  have cols := t.same_columns b.group w0.group b.proper w0.proper h
  have sub : P o ⊆ D \ P m := by
    intro u hu
    refine mem_sdiff.mpr ⟨b.group.2.2 hu,fun hm => ?_⟩
    exact ne ((t.separate red b.group w0.group h hu hm) ▸ b.hx)
  have e := w0.size
  have f := b.size
  exact ⟨eq_of_subset_of_card_le sub (by rw [card_sdiff_of_subset w0.group.2.2];omega),cols⟩

include c

theorem EmptyComparison.mate
    (hp : 2<p') (hq : 2<q')
    (test : ∀ u ∈ D, ∀ v ∈ D, α u≠α v → β u≠β v → Joint t u v)
    (perp : Perpendicular t l L β) (along : Along t H L α)
    (d : Fork t x z x' z') (a : Identified t m l n L x z)
    (b : Identified t o n l H x' z') :
    ∃ b, sameGroup t.dep j k D b ∧ P b=D \ P m ∧ Q b=Q m := by
  obtain ⟨hx,hz,ne⟩ := d.shares a.1 b.1
  obtain ⟨hx',hz',ne'⟩ := d.invert.shares b.1 a.1
  have bal := along _ _ _ _ _ _ b.1 a.1 ne' hx'
  have ext := (perp _ _ _ a.1 a.2.1).2
  have inc : P o \ P m ⊆ D \ P m := sdiff_subset_sdiff b.1.group.2.2 (Subset.refl _)
  have r := a.1.size
  have s := b.1.size
  have extra := inter_leftover r (show (P m).card=(P o).card by omega)
    ⟨x,mem_inter.mpr ⟨a.1.hx,hx⟩⟩
  obtain ⟨u,hu,v,hv,d1,d2⟩ := outside_cross hp hq inc bal ext
    ⟨z',mem_sdiff.mpr ⟨b.1.hz,hz'⟩⟩ extra
  have un := inc hu
  obtain ⟨vn,out⟩ := mem_sdiff.mp hv
  have vu : v ∉ P o := fun h => out (mem_sdiff.mpr ⟨h,(mem_sdiff.mp vn).2⟩)
  have uo := (mem_sdiff.mp hu).1
  have dif : colour t.eq u≠colour t.eq v :=
    fun e => vu ((t.saturated_colour b.1.group (mem_sdiff.mp vn).1).mpr (mem_image.mpr ⟨u,uo,e⟩))
  have j0 := test u (mem_sdiff.mp un).1 v (mem_sdiff.mp vn).1 d1 d2
  have cmp := a.1.exterior a.2.2 a.2.1 un vn dif
  rcases c.obtain_wave ⟨j0,dif,cmp⟩ with ⟨k,t0⟩|⟨k,t0⟩
  · exact ⟨k,t0.1.group,a.1.mate g.reduced t0.1 (mem_sdiff.mp un).2⟩
  have id := t.separate g.reduced t0.1.group b.1.group (t0.1.pos.trans b.1.pos.symm) t0.1.hx uo
  exact (vu (id ▸ t0.1.hz)).elim

theorem EmptyComparison.restore
    (hp : 2<p') (hq : 2<q')
    (test : ∀ u ∈ D, ∀ v ∈ D, α u≠α v → β u≠β v → Joint t u v)
    (perp : Perpendicular t l L β) (along : Along t H L α) (d : Twin t l n) :
    ∃ T, Available M A B D e P Q (sameGroup t.dep j k D) T ∧ Saturated A B (twisted (shearPhase e)) D T ∧
      ∀ y ∈ T, colour t.eq y=colour t.eq (f l) ∧ (y.val:ZMod (index p q j k))=L := by
  obtain ⟨m,o,x,z,x',z',h,fst,snd⟩ := c.opposite_halves d
  obtain ⟨m',gm',pm,qm⟩ := c.mate hp hq test perp along h fst snd
  obtain ⟨r,s,gate,u,v⟩ := fst.1.split
  obtain ⟨y,hy,ky⟩ := mem_image.mp fst.2.1
  have mem : y ∈ half (Q m) s (s y) := mem_filter.mpr ⟨hy,rfl⟩
  refine ⟨_,Or.inr ⟨m,m',fst.1.group,gm',qm,r,s,gate,u,v.trans pm.symm,s y,rfl⟩,gate.cols (s y),?_⟩
  intro w hw
  exact ⟨(many t.eq (gate.cols _).rank g.many hw mem).trans ky,
    (t.address fst.1.group (mem_filter.mp hw).1).trans fst.1.pos⟩

end OrderFour.Advance
