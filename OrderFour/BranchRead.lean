import OrderFour.VisitPath
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {S U V Z : Finset (Place N)}
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {i : Fin p}
variable {ρ : ZMod N →+* ZMod (q^b)} {k : Fin b}
variable {f g : ZMod N → Bool}
variable (env : Setting p q a b M A B)
variable {H H' : Marks N a} {G G' : Marks N b}
variable {L K J : Log p q a b M A B e}

variable {n : ℕ} {sched : Fin n → Visit p q a b M A B e} {ids : List (Fin n)}
variable {z0 z1 : Place N}

open Selections
variable {X : Finset ↥A}

def localPlan (A : Finset (ZMod N)) (π : ZMod N →+* ZMod (p^a)) (H : Marks N a)
    (y : ZMod N) : Plan ↥A p :=
  Selections.finite (fun x => digitsOf π x.val) (fun x => H x.val y)

def overColumn {A : Finset (ZMod N)} (X : Finset ↥A) (y : ZMod N) (z : Place N) :=
  (∀ x ∈ X, x.val ∈ z.row.pts) ∧ y ∈ z.col.pts

/-- Reading one of the two odd coordinates in an opening tree.
The statement allows a subset of the row support. -/
def Reads (P : Plan ↥A p) (X : Finset ↥A) (y : ZMod N)
    (V : Finset (Place N)) (r s : ℕ) :=
  Reading P X r ∧ ∀ i, ∃ z ∈ V, z.row.l=r+1 ∧ z.row.r=s ∧ overColumn (child P X r i) y z

include env in
omit [NeZero q] in
theorem Bypass.read {z z' : Place N} (t : Bypass p q a b A B e z z')
    (off : Signal H z.row.l false z.row.pts z.col.pts)
    (cover : overColumn X y z) :
    Reads (localPlan A π H y) X y {z'} z.row.l z.row.r := by
  have lt : z.row.l<a := by have := t.one;have := t.dest.left;omega
  let i : Fin a := ⟨z.row.l,lt⟩
  have parent : Root p q (i.val+1) z.row.r A z'.row.parent := by
    have h := t.dest.rows.shape
    rw [t.one,t.same] at h;exact h
  have inc : z.row.pts ⊆ z'.row.parent := by rw [t.rows];exact t.dest.rows.inside
  obtain ⟨x,hx⟩ := t.orig.sat.nr
  refine ⟨Or.inr ⟨?_,digitsOf π x i.val,?_⟩,?_⟩
  · intro u hu seen
    obtain ⟨j,m,e⟩ := mem_image.mp seen
    exact Bool.false_ne_true ((off _ (cover.1 u hu) _ cover.2 j e).mp m)
  · exact fun u hu => parent.shrink env.divleft (inc hx) π _ (inc (cover.1 u hu))
  intro m
  refine ⟨z',mem_singleton_self _,t.one,t.same,?_,?_⟩
  · intro u hu
    rw [← t.rows]
    exact cover.1 u (mem_filter.mp hu).1
  rw [← t.cols];exact cover.2

omit [NeZero N] [NeZero q] in
theorem read_line (on : Signal H j.rev.val true R T)
    (old : z0 ∈ family (colStrip D W R T π j s v)) (cover : overColumn X y z0) :
    Reads (localPlan A π H y) X y (family (rowStrip D W R T π j s v)) z0.row.l z0.row.r := by
  obtain ⟨k,rfl⟩ := mem_family.mp old
  have hy : y ∈ T := (mem_filter.mp cover.2).1
  refine ⟨Or.inl ?_,?_⟩
  · intro x hx
    exact mem_image.mpr ⟨j.rev,(on x.val (cover.1 x hx) y hy _ rfl).mpr rfl,rfl⟩
  intro i
  refine ⟨_,in_family _ i,rfl,rfl,?_,hy⟩
  intro x hx
  obtain ⟨hx,d⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨cover.1 _ hx,d⟩

omit [NeZero N] [NeZero p] [NeZero q] in
theorem over_swap (c : overColumn X y z0) : overColumn X y z0.swap := c

end OrderFour.Process
