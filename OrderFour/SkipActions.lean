import OrderFour.GateActions
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {d : Wing N} {j k : Place N}
variable {S U V Z : Finset (Place N)}

structure Bypass (p q a b : ℕ) (A B : Finset (ZMod N)) (e : Bool) (j k : Place N) : Prop where
  orig : Valid p q a b A B e j
  dest : Valid p q a b A B e k
  reduce : k.row.parent ⊆ j.row.parent
  expand : j.col.parent ⊆ k.col.parent
  rows : j.row.pts=k.row.pts
  cols : j.col.pts=k.col.pts
  one : k.row.l=j.row.l+1
  same : k.row.r=j.row.r

variable (h : Bypass p q a b A B e j k)

include h

theorem Bypass.reverse (env : Setting p q a b M A B) :
    Bypass p q a b B A e k.turn j.turn := by
  have := h.orig.left
  have := h.orig.right
  have := h.dest.left
  have := h.dest.right
  have := h.one
  have := h.same
  exact ⟨h.dest.mirror env.sp env.eq,h.orig.mirror env.sp env.eq,h.expand,h.reduce,
    h.cols.symm,h.rows.symm,show j.col.l=k.col.l+1 by omega,show j.col.r=k.col.r by omega⟩

theorem Bypass.transit :
    Transit j.row.parent j.col.parent j.row.pts j.col.pts
      k.row.parent k.col.parent k.row.pts k.col.pts := by
  rw [← h.rows,← h.cols]
  exact skipped h.reduce h.expand (h.rows.symm ▸ h.dest.rows.inside) h.orig.cols.inside

theorem Bypass.before :
    SectionAt p q a b A B e j.row.pts j.col.pts {j} := place_single h.orig

theorem Bypass.after :
    SectionAt p q a b A B e j.row.pts j.col.pts {k} := by
  rw [h.rows,h.cols]
  exact place_single h.dest

omit h
variable [NeZero p]

theorem Valid.skip (v0 : Valid p q a b A B e j) (env : Setting p q a b M A B)
    {π : ZMod N →+* ZMod (p^a)} (lt : j.row.l<a) {i : Fin p}
    (fixed : ∀ x ∈ j.row.pts, digitsOf π x j.row.l=i) : ∃ k, Bypass p q a b A B e j k := by
  let d : Fin a := ⟨j.row.l,lt⟩
  obtain ⟨D,root,inc,sm⟩ := Root.whole_of_fixed (j:=d) (π:=π)
    v0.rows.shape env.divleft v0.rows.inside fixed
  obtain ⟨y,hy⟩ := v0.sat.nt
  have wide := v0.cols.shape
  have l := v0.left
  have e : j.col.l=j.col.l-1+1 := by omega
  rw [e] at wide
  obtain ⟨W,r,w⟩ := wide.parent (v0.cols.inside hy)
  refine ⟨⟨⟨j.row.l+1,j.row.r,D,j.row.pts⟩,⟨j.col.l-1,j.col.r,W,j.col.pts⟩⟩,
    v0,⟨⟨inc,root⟩,⟨v0.cols.inside.trans w,r⟩,?_,v0.right,v0.sat⟩,sm,w,rfl,rfl,rfl,rfl⟩
  change j.row.l+1+(j.col.l-1)=a
  omega

end OrderFour.Process
