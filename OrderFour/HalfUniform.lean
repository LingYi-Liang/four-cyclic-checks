import OrderFour.EmptyComparison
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

def Perpendicular (t : Interior M A B D e P Q f π ρ j k) (l : ι)
    (L : ZMod (index p q j k)) (β : ZMod N → Fin q') : Prop :=
  ∀ m x z, HalfWave t m L x z → colour t.eq (f l) ∈ palette t.eq (Q m) →
    Balanced (P m) β ∧ Balanced (D \ P m) β

def Along (t : Interior M A B D e P Q f π ρ j k)
    (L H : ZMod (index p q j k)) (α : ZMod N → Fin p') : Prop :=
  ∀ m o x z x' z', HalfWave t m L x z → HalfWave t o H x' z' →
    P m≠P o → x ∈ P o → Balanced (P m \ P o) α

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem measure_halves {q' a' b' c r : ℕ} [NeZero c] {π' : ZMod N →+* ZMod (c^a')}
    {j' : Fin a'}
    (axis : ∀ R, R ⊆ D → ∀ y : ZMod N, (y.val:ZMod (index p q j k))=L →
      Aligned M q' b' r R π' j' (f l) y)
    (dis : ∀ m, sameGroup t.dep j k D m → t.key m=L → f l ∉ Q m) :
    Perpendicular t l L (primary π' j') := by
  intro m x z w0 mem
  obtain ⟨a,b,gate,h1,h2⟩ := w0.split
  have law (u) : Measured M e (half D a u) (Q m) (f l) (primary π' j') := by
    intro y hy
    have adj := axis (half D a u) (filter_subset _ _) _ ((t.address w0.group hy).trans w0.pos)
    have sat := gate.rows u
    exact adj.uniform sat.nr (sat.outside (deformed t.sp t.eq e) hy
      ((t.partition.sat l).cols (t.repr _)) (dis _ w0.group w0.pos))
  rw [← h2,← h1]
  exact ⟨(law false).equal t.eq mem,(law true).equal t.eq mem⟩

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem measure_along {q' a' b' c r : ℕ} [NeZero c] {π' : ZMod N →+* ZMod (c^a')}
    {j' : Fin a'}
    (axis : ∀ R, R ⊆ D → ∀ y w : ZMod N, (y.val:ZMod (index p q j k))=H →
      (w.val:ZMod (index p q j k))=L → Aligned M q' b' r R π' j' y w) :
    Along t L H (primary π' j') := by
  intro m o x z x' z' u v ne hx
  have h := axis (P m) u.group.2.2 (f o) (f m) v.pos u.pos
  rw [(proper_parts u.group v.group u.proper v.proper ne u.hx u.hz u.diff hx).2]
  exact (proper_uniform u.group v.group u.proper v.proper ne u.hx u.hz u.diff hx h).2

omit [Fintype ι] [NeZero q] in
theorem perpendicular_p {v : Fin p} (base : StateAt t i l u s) (d : u≠v) :
    Perpendicular t l (location t i v s) (primary π j) := by
  apply measure_halves (q':=q) (b':=b) (r:=k.val+1)
    (fun _ sub y pos => t.near_p sub base.2.2 pos d)
  intro m gm h bad
  have same := t.dep.cp m _ bad _ (t.repr _)
  rw [gm.1,show a-j.rev.val=j.val+1 by rw [Fin.val_rev];omega] at same
  exact (t.near_p (Subset.refl D) (y:=f l) (w:=f m) base.2.2 h d).change same

omit [Fintype ι] [NeZero p] in
theorem perpendicular_q {v : Fin q} (base : StateAt t i l u s) (d : s≠v) :
    Perpendicular t l (location t i u v) (primary ρ k) := by
  apply measure_halves (q':=p) (b':=a) (r:=j.val+1)
    (fun _ sub y pos => t.near_q sub base.2.2 pos d)
  intro m gm h bad
  have same := t.dep.cq m _ bad _ (t.repr _)
  rw [gm.2.1,show b-k.rev.val=k.val+1 by rw [Fin.val_rev];omega] at same
  exact (t.near_q (Subset.refl D) (y:=f l) (w:=f m) base.2.2 h d).change same

omit [Fintype ι] [NeZero q] in
theorem along_p {v : Fin p} (d : u≠v) :
    Along t (location t i u s) (location t i v s) (primary π j) :=
  measure_along (q':=q) (b':=b) (r:=k.val+1)
    (fun _ sub _ _ a b => t.near_p sub a b d.symm)

omit [Fintype ι] [NeZero p] in
theorem along_q {v : Fin q} (d : s≠v) :
    Along t (location t i u s) (location t i u v) (primary ρ k) :=
  measure_along (q':=p) (b':=a) (r:=j.val+1)
    (fun _ sub _ _ a b => t.near_q sub a b d.symm)

end OrderFour.Advance
