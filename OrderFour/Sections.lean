import OrderFour.Positions
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {d : Wing N} {j k : Place N}
variable {S U V Z : Finset (Place N)}

/-- A portion of a stage covering R by T. Empty exterior portions
are allowed when a replacement uses every state. -/
structure SectionAt (p q a b : ℕ) (A B : Finset (ZMod N)) (e : Bool)
    (R T : Finset (ZMod N)) (S : Finset (Place N)) : Prop where
  legal : ∀ j ∈ S, Valid p q a b A B e j
  region : ∀ j ∈ S, j.row.pts ⊆ R ∧ j.col.pts ⊆ T
  cover : ∀ x ∈ R, ∀ y ∈ T, ∃! j, j ∈ S ∧ j.has x y

abbrev Stage (p q a b : ℕ) (A B : Finset (ZMod N)) (e : Bool) (S : Finset (Place N)) :=
  SectionAt p q a b A B e A B S

variable (h : Stage p q a b A B e S) (l : SectionAt p q a b A B e R T U)
    (n : SectionAt p q a b A B e R T V)
include h

theorem SectionAt.same (mj : j ∈ S) (mk : k ∈ S)
    (a1 : j.has x y) (b1 : k.has x y) : j=k := by
  have sat := (h.legal j mj).sat
  exact (h.cover x (sat.rows a1.1) y (sat.cols a1.2)).unique ⟨mj,a1⟩ ⟨mk,b1⟩

theorem SectionAt.partition :
    Partition A B (twisted (shearPhase e)) (fun j : ↥S => j.val.row.pts)
      (fun j : ↥S => j.val.col.pts) := by
  refine ⟨fun i => (h.legal _ i.property).sat,?_⟩
  intro x hx y hy
  obtain ⟨j,⟨mj,m⟩,only⟩ := h.cover x hx y hy
  exact ⟨⟨j,mj⟩,m,fun k u => Subtype.ext (only _ ⟨k.property,u⟩)⟩

def SectionAt.depths (h : Stage p q a b A B e S) :
    Depths p q a b (fun j : ↥S => j.val.row.pts) (fun j : ↥S => j.val.col.pts) where
  l := fun i => i.val.row.l
  r := fun i => i.val.row.r
  left := fun i => Nat.le.intro (h.legal _ i.property).left
  right := fun i => Nat.le.intro (h.legal _ i.property).right
  rp := fun i _ hx _ hz => ((h.legal _ i.property).rows.common hx hz).1
  rq := fun i _ hx _ hz => ((h.legal _ i.property).rows.common hx hz).2
  cp := by
    intro i y hy w hw
    have v := h.legal _ i.property
    rw [← v.left,Nat.add_sub_cancel_left];exact (v.cols.common hy hw).1
  cq := by
    intro i y hy w hw
    have v := h.legal _ i.property
    rw [← v.right,Nat.add_sub_cancel_left];exact (v.cols.common hy hw).2

include l

theorem SectionAt.outside (sub : U ⊆ S) (mj : j ∈ S \ U) (m : j.has x y) :
    ¬(x ∈ R ∧ y ∈ T) := by
  rintro ⟨hx,hy⟩
  obtain ⟨i,⟨hi,hit⟩,_⟩ := l.cover _ hx _ hy
  exact (mem_sdiff.mp mj).2 ((h.same (sub hi) (mem_sdiff.mp mj).1 hit m) ▸ hi)

include n

theorem SectionAt.clear (sub : U ⊆ S) : Disjoint V (S \ U) := by
  apply disjoint_left.mpr
  intro j hj m
  have a0 := n.legal _ hj
  obtain ⟨x,hx⟩ := a0.sat.nr
  obtain ⟨y,hy⟩ := a0.sat.nt
  exact h.outside l sub m (x:=x) (y:=y) ⟨hx,hy⟩ ⟨(n.region _ hj).1 hx,(n.region _ hj).2 hy⟩

theorem SectionAt.replace (sub : U ⊆ S) : Stage p q a b A B e (V ∪ (S \ U)) := by
  have good (j) (m : j ∈ V ∪ (S \ U)) : Valid p q a b A B e j :=
    (mem_union.mp m).elim (n.legal _) (fun e => h.legal _ (mem_sdiff.mp e).1)
  refine ⟨good,fun j m => ⟨(good j m).sat.rows,(good j m).sat.cols⟩,?_⟩
  intro x hx y hy
  by_cases hit : x ∈ R ∧ y ∈ T
  · obtain ⟨i,⟨mi,old⟩,only⟩ := n.cover x hit.1 y hit.2
    refine ⟨i,⟨mem_union_left _ mi,old⟩,?_⟩
    rintro j ⟨m,m0⟩
    exact (mem_union.mp m).elim (fun k => only j ⟨k,m0⟩)
      (fun k => (h.outside l sub k m0 hit).elim)
  obtain ⟨i,⟨mi,old⟩,only⟩ := h.cover x hx y hy
  have out : i ∉ U := fun e => hit ⟨(l.region _ e).1 old.1,(l.region _ e).2 old.2⟩
  refine ⟨i,⟨mem_union_right _ (mem_sdiff.mpr ⟨mi,out⟩),old⟩,?_⟩
  rintro j ⟨m,m0⟩
  rcases mem_union.mp m with e|e
  · exact (hit ⟨(n.region _ e).1 m0.1,(n.region _ e).2 m0.2⟩).elim
  exact only _ ⟨(mem_sdiff.mp e).1,m0⟩

end OrderFour.Process
