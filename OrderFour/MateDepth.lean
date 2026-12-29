import OrderFour.CornerNeighbours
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


variable {n : ι}

omit [NeZero p] [NeZero q] [Fintype ι] in
theorem Interior.depth_test (pr : Primes p q)
    (inside : P n ⊆ D) (odd : (P n).card%2=1)
    (lp : t.dep.l n>j.rev.val → ∃ y ∈ Q n, ∃ w ∈ B, w ∉ Q n ∧
      Same p j.val y w ∧ Same q (k.val+1) y w)
    (lq : t.dep.r n>k.rev.val → ∃ y ∈ Q n, ∃ w ∈ B, w ∉ Q n ∧
      Same p (j.val+1) y w ∧ Same q k.val y w) :
    sameGroup t.dep j k D n := by
  have le := t.level n
  have eq := t.eq.trans (congrArg (4*·) t.size)
  have sat := t.partition.sat n
  by_cases l : t.dep.l n>j.rev.val
  · obtain ⟨y,hy,w,hw,no,px,qx⟩ := lp l
    exfalso;apply no
    exact sat.odd_full eq pr t.sp odd hy hw (t.dep.rp n)
      (fun _ hx _ hz => (t.parent (inside hx) (inside hz)).2)
      (px.symm.before (by rw [Fin.val_rev] at l;omega))
      (qx.symm.before (by rw [Fin.val_rev];omega))
  by_cases r : t.dep.r n>k.rev.val
  · obtain ⟨y,hy,w,hw,no,px,qx⟩ := lq r
    exfalso;apply no
    exact sat.odd_full eq pr t.sp odd hy hw
      (fun _ hx _ hz => (t.parent (inside hx) (inside hz)).1)
      (t.dep.rq n) (px.symm.before (by rw [Fin.val_rev];omega))
      (qx.symm.before (by rw [Fin.val_rev] at r;omega))
  exact ⟨by omega,by omega,inside⟩

omit [NeZero p] [NeZero q] in
theorem Interior.neighbour_mate (pr : Primes p q)
    (gm : sameGroup t.dep j k D m)
    (sat : Saturated A B (twisted (shearPhase e)) (D \ P m) (Q m))
    (odd : (D \ P m).card%2=1)
    (lp : ∀ y ∈ Q m, NeighbourAt p q (a-t.dep.l m-1) (b-t.dep.r m) P Q D y)
    (lq : ∀ y ∈ Q m, NeighbourAt p q (a-t.dep.l m) (b-t.dep.r m-1) P Q D y) :
    ∃ n, sameGroup t.dep j k D n ∧ P n=D \ P m ∧ Q n=Q m := by
  have eq := t.eq.trans (congrArg (4*·) t.size)
  obtain ⟨n,pn,qn⟩ := two_neighbours eq pr t.sp t.partition t.dep m
    (by rw [gm.1,gm.2.1];exact t.level) (by rw [gm.1,gm.2.1];exact t.whole)
    gm.2.2 sat odd lp lq
  have inc : P n ⊆ D := by rw [pn];exact sdiff_subset
  have away {u v : ℕ} (h : ∀ y ∈ Q m, NeighbourAt p q u v P Q D y) :
      ∃ y ∈ Q n, ∃ w ∈ B, w ∉ Q n ∧ Same p u y w ∧ Same q v y w := by
    obtain ⟨y,hy⟩ := sat.nt
    obtain ⟨i,pi,w,hw,a,b⟩ := h _ hy
    obtain ⟨x,hx⟩ := (t.partition.sat n).nr
    have diff : i≠n := by
      rintro rfl
      obtain ⟨z,hz⟩ := (t.partition.sat m).nr
      have k := gm.2.2 hz
      rw [← pi,pn] at k
      exact (mem_sdiff.mp k).2 hz
    have dx : x ∈ P i := by rw [pi];exact inc hx
    exact ⟨y,by rw [qn];exact hy,w,(t.partition.sat i).cols hw,
      disjoint_left.mp (t.partition.disjoint_on_row dx hx diff) hw,a,b⟩
  have one := away lp
  have two := away lq
  rw [gm.1,gm.2.1,Fin.val_rev,Fin.val_rev,
    show a-(a-(j.val+1))-1=j.val by omega,show b-(b-(k.val+1))=k.val+1 by omega] at one
  rw [gm.1,gm.2.1,Fin.val_rev,Fin.val_rev,
    show a-(a-(j.val+1))=j.val+1 by omega,show b-(b-(k.val+1))-1=k.val by omega] at two
  exact ⟨n,t.depth_test pr inc (by rw [pn];exact odd) (fun _ => one) (fun _ => two),pn,qn⟩

end OrderFour.Advance
