import OrderFour.RepeatedMove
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

omit [Fintype ι] [NeZero p] [NeZero q] [NeZero N] in
theorem shared_change {X Y Z : Type} {f : X → Y} {h : X → Z}
    (hf : Varies f) (hh : Varies h) : ∃ i j, f i≠f j ∧ h i≠h j := by
  obtain ⟨i,j,d⟩ := hf
  by_cases a : h i=h j
  · obtain ⟨k,l,u⟩ := hh
    have e : ∃ k, h i≠h k := by
      by_cases r : h i=h k
      · exact ⟨l,fun e => u (r.symm.trans e)⟩
      exact ⟨k,r⟩
    obtain ⟨w,t⟩ := e
    by_cases r : f i=f w
    · exact ⟨j,w,fun eq => d (r.trans eq.symm),fun eq => t (a.trans eq)⟩
    exact ⟨i,w,r,t⟩
  exact ⟨i,j,d,a⟩

omit [Fintype ι] [NeZero q] [NeZero p] in
theorem ThreeDistinct.varies {r : Fin p → ι} (three : ThreeDistinct t r)
    (ne : colour t.eq x≠colour t.eq z) :
    Varies (fun u => contrast M e x z (f (r u))) := by
  have := three.1
  let a : Fin p := ⟨0,by omega⟩
  let b : Fin p := ⟨1,by omega⟩
  let c : Fin p := ⟨2,by omega⟩
  have d (l n : Fin p) (k : l≠n) :
      colour t.eq (f (r l))≠colour t.eq (f (r n)) := fun h => k (three.2 h)
  by_contra! no
  unfold Varies at no
  push Not at no
  exact ne (three_tones t.eq t.odd (d a b (by simp [a,b])) (d a c (by simp [a,c]))
    (d b c (by simp [b,c])) (no a b) (no a c))

omit [Fintype ι] in
theorem Identified.fork_p (a : Identified t m l n L x z)
    (joint : Joint t x z) (hq : 2<q) (perp : Perpendicular t l L (primary ρ k)) :
    ∃ x z x' z', Fork t x z x' z' := by
  obtain ⟨h1,h2⟩ := perp _ _ _ a.1 a.2.1
  have sub := a.1.group.2.2
  have ne : (D \ P m).Nonempty := sdiff_nonempty.mpr (fun h => a.1.proper (Subset.antisymm sub h))
  have sep : ∃ u ∈ P m, ∃ v ∈ (D \ P m),
      primary ρ k u≠primary ρ k v ∧ primary π j u≠primary π j v := by
    by_contra! no
    obtain ⟨_,eq⟩ := forced_fixed h1 h2 (t.partition.sat m).nr ne hq no
    rw [union_sdiff_of_subset sub] at eq
    exact joint.left ((eq _ joint.hx).trans (eq _ joint.hz).symm)
  obtain ⟨u,hu,v,hv,d,b⟩ := sep
  have edge : Joint t u v := ⟨sub hu,(mem_sdiff.mp hv).1,b,d⟩
  have out {w : ZMod N} (h : w ∈ P m) := a.1.outside edge.hz (mem_sdiff.mp hv).2 h
  rcases cover_two a.1.hx a.1.hz a.1.diff (t.proper a.1.group a.1.proper).2 u hu with h|h
  · exact ⟨x,z,u,v,joint,edge,h.symm,a.1.diff,out hu,out a.1.hz⟩
  exact ⟨z,x,u,v,joint.flip_pair,edge,h.symm,a.1.diff.symm,out hu,out a.1.hx⟩

include g in
theorem ManyColours.three_seen (pr : Primes p q)
    {r : Fin p → ι} (run : ColumnRun t i 0 r) (three : ThreeDistinct t r)
    (j0 : Joint t x z) (ne : colour t.eq x≠colour t.eq z) : Candidate t := by
  by_cases h : ∀ s, g.col s=g.col 0
  · have left (u : Fin p) : g.row u=g.row 0 :=
      ((g.present _ _).mp (show Present t (location t i u 0) from ⟨r u,run u⟩)).trans g.home.symm
    exact Or.inr ⟨i,g.group,Or.inl (Or.inl (g.complete_table pr left h))⟩
  push Not at h
  obtain ⟨s,miss⟩ := h
  have nz : 0≠s := by rintro rfl;exact miss rfl
  obtain ⟨u,v,d⟩ := three.varies ne
  have a : StateAt t i (r u) u 0 := run u
  have b : StateAt t i (r v) v 0 := run v
  have first : Detected t (f (r u)) (f (r v)) x z := ⟨j0,ne,d⟩
  have fork : ∃ x z x' z', Fork t x z x' z' := by
    rcases (g.vacant_p a b miss).obtain_wave first with ⟨m,A⟩|⟨m,A⟩
    · exact A.fork_p j0 (pr.odd.trans pr.lt) (perpendicular_q a nz)
    exact A.fork_p j0 (pr.odd.trans pr.lt) (perpendicular_q b nz)
  obtain ⟨x,z,x',z',d0⟩ := fork
  obtain ⟨u,v,d1,d2⟩ := shared_change (three.varies d0.first) (three.varies d0.second)
  have twin : Twin t (r u) (r v) := ⟨x,z,x',z',d0,d1,d2⟩
  exact g.prepare_p pr (run u) (run v) (fun h => twin.distinct (congrArg r h)) twin

end OrderFour.Advance
