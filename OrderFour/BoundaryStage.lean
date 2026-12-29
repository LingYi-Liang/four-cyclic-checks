import OrderFour.StageOffers
import OrderFour.BoundaryMove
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
variable (l : Least M A B e π ρ S)

variable (m : ↥S)

omit [NeZero p] [NeZero q] [NeZero N] in
theorem exchange_member (m : ↥S) : m.val.swap ∈ exchange S := mem_map.mpr ⟨m.val,m.property,rfl⟩

def shallow (m : ↥S) := ∀ i ∈ S, m.val.row.l+m.val.row.r ≤ i.row.l+i.row.r

omit [NeZero p] [NeZero q] [NeZero N] in
theorem shallow.swap (h : shallow m) : shallow (S:=exchange S) ⟨_,exchange_member m⟩ := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  change m.val.row.r+m.val.row.l ≤ j.row.r+j.row.l
  have := h j hj
  omega

omit [NeZero q] [NeZero N] in
theorem Dynamic.not_fixed (h : Dynamic π r R) (lt : r<a)
    {i} (fixed : ∀ x ∈ R, digitsOf π x r=i) : False := by
  obtain ⟨x,hx,z,hz,diff⟩ := h lt
  exact diff ((fixed x hx).trans (fixed z hz).symm)

include env l

theorem Least.boundary (low : shallow m)
    (h : m.val.row.l<a) (right : m.val.row.r=b) : False := by
  let j : Fin a := (⟨m.val.row.l,h⟩ : Fin a).rev
  have left : m.val.row.l=j.rev.val := by simp [j]
  have pos : Level j.rev.val b m := ⟨left,right⟩
  let D := m.val.row.parent
  have parent : Root p q j.rev.val b A D := by
    rw [← left,← right];exact (l.stage.legal _ m.property).rows.shape
  choose f occ using fun i : ↥S => (l.stage.legal _ i.property).sat.nt
  have lev (i : ↥S) : j.rev.val+b ≤ i.val.row.l+i.val.row.r := by
    rw [← left,← right];exact low _ i.property
  let t : Boundary M q b A B D e (rowsOf S) (colsOf S) f π j :=
    ⟨env.hp,env.cop,env.sp,env.eq,env.sz,env.odd,env.two,l.stage.partition,
      occ,l.stage.depths,lev,parent.sub,parent.full⟩
  have at0 : AtDepth t.dep j D m := ⟨left,right,(l.stage.legal _ m.property).rows.inside⟩
  have atL (i : ↥S) (hi : AtDepth t.dep j D i) : Level j.rev.val b i := ⟨hi.1,hi.2.1⟩
  rcases t.move env.two with ⟨i,k,_,hi,hk,mi,mk,_,_,gate,a,b,_⟩|advance
  · exact l.forbid_gate env parent j.rev.isLt.le le_rfl (atL i hi) (atL k hk) mi mk gate a b
  obtain ⟨p0,q0⟩ := l.dynamic env pos
  rcases advance m at0 with ⟨_,fixed⟩|⟨r,d,_,_,all⟩
  · exact p0.not_fixed j.rev.isLt fixed
  apply l.toLowest.refuse env parent le_rfl q0 d
  intro i
  obtain ⟨a,b,c⟩ := all i
  rw [← c,← b];exact (atL _ a).listed

end OrderFour.Process
