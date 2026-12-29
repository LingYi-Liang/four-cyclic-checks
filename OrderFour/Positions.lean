import OrderFour.Support
import OrderFour.ReverseLine
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}


/-- A support and its whole prefix class. Both depths are recorded
on both sides, which makes reversal an involution on the nose. -/
structure Wing (N : ℕ) where
  l : ℕ
  r : ℕ
  parent : Finset (ZMod N)
  pts : Finset (ZMod N)

structure Place (N : ℕ) where
  row : Wing N
  col : Wing N

variable {r s u v : ℕ} {d : Wing N} {j k : Place N}

def Wing.swap (d : Wing N) : Wing N := ⟨d.r,d.l,d.parent,d.pts⟩
def Place.swap (j : Place N) : Place N := ⟨j.row.swap,j.col.swap⟩
def Place.turn (j : Place N) : Place N := ⟨j.col,j.row⟩

def up (N : ℕ) : Place N ≃ Place N := ⟨Place.turn,Place.turn,fun _ => rfl,fun _ => rfl⟩
def across (N : ℕ) : Place N ≃ Place N := ⟨Place.swap,Place.swap,fun _ => rfl,fun _ => rfl⟩

def Place.has (j : Place N) (x y : ZMod N) := x ∈ j.row.pts ∧ y ∈ j.col.pts

structure Root (p q r s : ℕ) (A D : Finset (ZMod N)) : Prop where
  sub : D ⊆ A
  full : WholeAt p q r s A D

structure ValidWing (p q : ℕ) (A : Finset (ZMod N)) (d : Wing N) : Prop where
  inside : d.pts ⊆ d.parent
  shape : Root p q d.l d.r A d.parent

structure Valid (p q a b : ℕ) (A B : Finset (ZMod N)) (e : Bool) (j : Place N) : Prop where
  rows : ValidWing p q A j.row
  cols : ValidWing p q B j.col
  left : j.row.l+j.col.l=a
  right : j.row.r+j.col.r=b
  sat : Saturated A B (twisted (shearPhase e)) j.row.pts j.col.pts

omit [NeZero N] in
theorem Root.common (h : Root p q r s A D) (hx : x ∈ D) (hz : z ∈ D) :
    Same p r x z ∧ Same q s x z := (h.full _ hx _ (h.sub hz)).mp hz

omit [NeZero N] in
theorem Root.exchange (h : Root p q r s A D) : Root q p s r A D :=
  ⟨h.sub,fun x hx z hz => (h.full x hx z hz).trans and_comm⟩

omit [NeZero N] in
theorem Root.unique (h : Root p q r s A D) (k : Root p q r s A W)
    (hx : x ∈ D) (hw : x ∈ W) : D=W :=
  Subset.antisymm (fun _ hz => (k.full _ hw _ (h.sub hz)).mpr (h.common hx hz))
    (fun _ hz => (h.full _ hx _ (k.sub hz)).mpr (k.common hw hz))

omit [NeZero N] in
theorem ValidWing.exchange (h : ValidWing p q A d) :
    ValidWing q p A d.swap := ⟨h.inside,h.shape.exchange⟩

omit [NeZero N] in
theorem ValidWing.common (h : ValidWing p q A d) (hx : x ∈ d.pts) (hz : z ∈ d.pts) :
    Same p d.l x z ∧ Same q d.r x z := h.shape.common (h.inside hx) (h.inside hz)

theorem Valid.exchange (h : Valid p q a b A B e j) :
    Valid q p b a A B e j.swap := ⟨h.rows.exchange,h.cols.exchange,h.right,h.left,h.sat⟩

theorem Valid.mirror (h : Valid p q a b A B e j) (sp : Spectral A B) (eq : N=4*M) :
    Valid p q a b B A e j.turn := by
  have rev := h.sat.reverse (Pairing.signed sp eq e)
  rw [transpose_shear] at rev
  exact ⟨h.cols,h.rows,(Nat.add_comm _ _).trans h.left,(Nat.add_comm _ _).trans h.right,rev⟩

theorem Valid.row_eq (h : Valid p q a b A B e j) (g : Valid p q a b A B e k)
    (pts : j.row.pts=k.row.pts) (l : j.row.l=k.row.l) (r : j.row.r=k.row.r) :
    j.row.parent=k.row.parent := by
  obtain ⟨x,hx⟩ := h.sat.nr
  have t := h.rows.shape
  rw [l,r] at t
  exact t.unique g.rows.shape (h.rows.inside hx) (g.rows.inside (pts ▸ hx))

def around (p q r s : ℕ) (A : Finset (ZMod N)) (x : ZMod N) :=
  A.filter fun y => Same p r x y ∧ Same q s x y

omit [NeZero N] in
theorem root_around (A : Finset (ZMod N)) (p q r s : ℕ) (x : ZMod N) :
    Root p q r s A (around p q r s A x) := by
  refine ⟨filter_subset _ _,?_⟩
  intro y hy z hz
  have t := (mem_filter.mp hy).2
  have join {l k} {x y z : ZMod N} (a : Same l k x y) (b : Same l k y z) : Same l k x z := by
    unfold Same
    rw [← sub_add_sub_cancel x y z]
    exact dvd_add a b
  rw [around,mem_filter,and_iff_right hz]
  exact ⟨fun h => ⟨join t.1.symm h.1,join t.2.symm h.2⟩,
    fun h => ⟨join t.1 h.1,join t.2 h.2⟩⟩

end OrderFour.Process
