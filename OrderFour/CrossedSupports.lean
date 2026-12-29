import OrderFour.OffDiagonal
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


variable {l n : ι} (hp : 2<p) (hq : 2<q)


theorem OppositeBlocks.rich (g : OppositeBlocks t i) (c : Corners t i u s)
    (hp : 2<p) (hq : 2<q) : Rich t i g.x ∧ Rich t i g.z := by
  let L := inBlock t i g.x
  let R := inBlock t i g.z
  have un : P i=L ∪ R := by
    ext y
    simp only [L,R,inBlock,patch,mem_filter,mem_union]
    exact ⟨fun h => (g.data.colours y h).imp (fun m => ⟨h,m⟩) (fun m => ⟨h,m⟩),
      fun s => s.elim And.left And.left⟩
  have dis : Disjoint L R := disjoint_left.mpr fun _ h k =>
    g.diff ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  have size := congrArg Finset.card un
  rw [card_union_of_disjoint dis] at size
  rcases Nat.le_total L.card R.card with l|l
  · have ge : (P i).card≤2*R.card := by omega
    have varied : Varied t i g.z :=
      g.data.major c.red g.fixed hp hq g.diag g.scale (filter_subset _ _) ge
    exact (c.uniform g.data.hz g.data.hx g.diff.symm varied).symm
  · have ge : (P i).card≤2*L.card := by omega
    have varied : Varied t i g.x :=
      g.data.major c.red g.fixed hp hq g.diag g.scale (filter_subset _ _) ge
    exact c.uniform g.data.hx g.data.hz g.diff varied

omit [NeZero p] [NeZero q] [NeZero N] [Fintype ι] in
theorem four_all (a b d e r : ZMod 4) (ab : a≠b) (ad : a≠d) (ae : a≠e)
    (bd : b≠d) (be : b≠e) (de : d≠e) :
    r=a ∨ r=b ∨ r=d ∨ r=e := by
  revert a b d e r
  decide

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem two_exhaust {l n : ι}
    (g : sameGroup t.dep j k D i) (gl : sameGroup t.dep j k D l)
    (gn : sameGroup t.dep j k D n) (hx : x ∈ P i) (hz : z ∈ P i)
    (diff : colour t.eq x≠colour t.eq z)
    (lx : x ∈ P l) (nz : z ∈ P n) (dl : P l≠P i) (dn : P n≠P i)
    (ls : (P l).card=(P i).card) (ns : (P n).card=(P i).card)
    (dj : Disjoint (P l) (P n)) :
    D=P l ∪ P n := by
  have pick (r : ι) (ne : P r≠P i) (sz : (P r).card=(P i).card) :
      ∃ u ∈ P r, u ∉ P i := by
    by_contra! no
    exact ne (eq_of_subset_of_card_le (fun _ m => no _ m) sz.ge)
  obtain ⟨a,ma,na⟩ := pick l dl ls
  obtain ⟨b,mb,nb⟩ := pick n dn ns
  have out (a) (da : a ∈ D) (no : a ∉ P i) (w) (hw : w ∈ P i) : colour t.eq w≠colour t.eq a :=
    fun he => no ((t.saturated_colour g da).mpr (by rw [← he];exact mem_image_of_mem _ hw))
  have ab : colour t.eq a≠colour t.eq b := by
    intro he
    have h := (t.saturated_colour gn (gl.2.2 ma)).mpr (by rw [he];exact mem_image_of_mem _ mb)
    exact disjoint_left.mp dj ma h
  refine Subset.antisymm (fun w hw => ?_) (union_subset gl.2.2 gn.2.2)
  rcases four_all _ _ _ _ (colour t.eq w) diff (out _ (gl.2.2 ma) na _ hx)
      (out _ (gn.2.2 mb) nb _ hx) (out _ (gl.2.2 ma) na _ hz)
      (out _ (gn.2.2 mb) nb _ hz) ab with e|e|e|e
  · exact mem_union_left _ ((t.saturated_colour gl hw).mpr (by rw [e];exact mem_image_of_mem _ lx))
  · exact mem_union_right _ ((t.saturated_colour gn hw).mpr (by rw [e];exact mem_image_of_mem _ nz))
  · exact mem_union_left _ ((t.saturated_colour gl hw).mpr (by rw [e];exact mem_image_of_mem _ ma))
  · exact mem_union_right _ ((t.saturated_colour gn hw).mpr (by rw [e];exact mem_image_of_mem _ mb))

omit [Fintype ι] in
theorem Interior.same_columns (gl : sameGroup t.dep j k D l) (gn : sameGroup t.dep j k D n)
    (ll : P l≠D) (nn : P n≠D) (lab : t.key l=t.key n) : Q l=Q n := by
  have lo := (t.proper gl ll).1
  have no := (t.proper gn nn).1
  exact Subset.antisymm
    (fun _ hy => t.odd_full gn no ((t.partition.sat l).cols hy) ((t.address gl hy).trans lab))
    (fun _ hy => t.odd_full gl lo ((t.partition.sat n).cols hy) ((t.address gn hy).trans lab.symm))

end OrderFour.Advance
