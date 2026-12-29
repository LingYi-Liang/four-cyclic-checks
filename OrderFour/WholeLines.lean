import OrderFour.Frontier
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

include g

omit [Fintype ι] in
theorem ManyColours.home : g.row 0=g.col 0 :=
  (g.whereWhole 0 0).mp ⟨i,g.full,by simp [location,Interior.key]⟩

omit [Fintype ι] in
theorem ManyColours.point (u : Fin p) (s : Fin q) (hit : g.row u=g.col s) :
    ∃ m, sameGroup t.dep j k D m ∧ P m=D ∧ t.key m=location t i u s := by
  obtain ⟨m,pm,eq⟩ := (g.whereWhole u s).mpr hit
  exact ⟨m,t.rel g.hx g.left g.right (by rw [pm];exact g.hx)
    (by rw [pm];exact g.hz),pm,eq⟩

omit [Fintype ι] in
theorem ManyColours.same_column {m : ι} (pm : P m=D) (y : ZMod N) (hy : y ∈ Q m) :
    colour t.eq y=colour t.eq (f m) :=
  Advance.many t.eq (show RankOne (twisted (shearPhase e)) D (Q m)
    from pm ▸ (t.partition.sat m).rank) g.many hy (t.repr _)

omit g [Fintype ι] [NeZero p] [NeZero q] in
def SameLabel (t : Interior M A B D e P Q f π ρ j k) (i : ι) (u : Fin p) (s : Fin q) :=
  ∃ m, sameGroup t.dep j k D m ∧ P m=D ∧ t.key m=location t i u s ∧
    colour t.eq (f m)=colour t.eq (f i)

omit [Fintype ι] in
theorem ManyColours.take {l : ℕ} [NeZero l] (u : Fin l)
    (w : ∃ m, sameGroup t.dep j k D m ∧ P m=D ∧
      t.key m=t.key i+u.val • (↑(index p q j k/l):ZMod (index p q j k)) ∧
      colour t.eq (f m)=colour t.eq (f i)) :
    ∃ m, P m=P i ∧ Q m ⊆ B.filter (fun y => colour t.eq y=colour t.eq (f i)) ∧
      (u=0 → m=i) ∧ (∀ y ∈ Q m, (y.val:ZMod (index p q j k))=
        t.key i+u.val • (↑(index p q j k/l):ZMod (index p q j k))) := by
  obtain ⟨m,gm,pm,eq,same⟩ := w
  refine ⟨m,pm.trans g.full.symm,fun y hy => mem_filter.mpr
    ⟨(t.partition.sat m).cols hy,(g.same_column pm y hy).trans same⟩,?_,
    fun _ hy => (t.address gm hy).trans eq⟩
  intro z
  exact g.reduced m gm pm i g.group g.full (by simpa [z] using eq)

omit [Fintype ι] in
theorem ManyColours.line (h : (∀ l, SameLabel t i l 0) ∨ (∀ r, SameLabel t i 0 r)) :
    Move M A B D e P Q i π ρ j k := by
  let n := index p q j k
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  let V := B.filter (fun y => colour t.eq y=colour t.eq (f i))
  have sig : RankOne (vertical M e) (P i) V :=
    vertical_one_column t.eq t.odd (fun _ hy _ hw =>
      (mem_filter.mp hy).2.trans (mem_filter.mp hw).2.symm)
  right;right
  rcases h with left|right
  · left
    refine local_line (m:=k.val+1) t.hp t.cop (n:=n) (L:=t.key i) rfl π
      g.group.2.2 ?_ ?_ t.repr t.partition.sat ?_ sig
    · exact fun _ hx _ hy => common_prefix π t.first j.rev.isLt.le
        (t.parent (g.group.2.2 hx) (g.group.2.2 hy)).1
    · exact fun _ hx _ hy => (t.parent (g.group.2.2 hx) (g.group.2.2 hy)).2.before (by rw [Fin.val_rev])
    · intro u;apply g.take u
      simpa only [SameLabel,location,Fin.val_zero,zero_smul,add_zero] using left u
  · right
    refine local_line (m:=j.val+1) t.hq t.cop.symm (n:=n) (L:=t.key i) (mul_comm _ _) ρ
      g.group.2.2 ?_ ?_ t.repr t.partition.sat ?_ sig
    · exact fun _ hx _ hy => common_prefix ρ t.second k.rev.isLt.le
        (t.parent (g.group.2.2 hx) (g.group.2.2 hy)).2
    · exact fun _ hx _ hy => (t.parent (g.group.2.2 hx) (g.group.2.2 hy)).1.before (by rw [Fin.val_rev])
    · intro u;apply g.take u
      simpa only [SameLabel,location,Fin.val_zero,zero_smul,add_zero] using right u

end OrderFour.Advance
