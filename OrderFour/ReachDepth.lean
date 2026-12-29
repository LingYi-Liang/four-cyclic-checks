import OrderFour.UseCandidate
import OrderFour.InteriorProgress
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

include env l

theorem Least.interior (pr : Primes p q) (low : shallow m)
    (col : Admissible env.eq S) (h : m.val.row.l<a) (r : m.val.row.r<b) : False := by
  let j : Fin a := (⟨m.val.row.l,h⟩ : Fin a).rev
  let k : Fin b := (⟨m.val.row.r,r⟩ : Fin b).rev
  have left : m.val.row.l=j.rev.val := by simp [j]
  have right : m.val.row.r=k.rev.val := by simp [k]
  let D := m.val.row.parent
  have parent : Root p q j.rev.val k.rev.val A D := by
    rw [← left,← right];exact (l.stage.legal _ m.property).rows.shape
  choose f occ using fun i : ↥S => (l.stage.legal _ i.property).sat.nt
  have lev (i : ↥S) : j.rev.val+k.rev.val ≤ i.val.row.l+i.val.row.r := by
    rw [← left,← right];exact low _ i.property
  let t : Interior M A B D e (rowsOf S) (colsOf S) f π ρ j k :=
    ⟨env.hp,env.hq,env.cop,env.sp,env.eq,env.sz,env.odd,env.two,l.stage.partition,
      occ,l.stage.depths,lev,parent.sub,parent.full⟩
  have at0 : sameGroup t.dep j k D m := ⟨left,right,(l.stage.legal _ m.property).rows.inside⟩
  refine l.no_candidate env t rfl ?_
  rcases t.frontier pr at0 (fun i => col _ i.property) with done|⟨i,⟨g⟩⟩
  · exact done
  rcases g.cases pr with move|bad
  · exact Or.inr ⟨i,g.group,Or.inl (Or.inl move)⟩
  cases bad with
  | opposite a b l r =>
    have diag : DoublePattern g := ⟨⟨a,0,l⟩,⟨b,0,r⟩⟩
    exact diag.progress pr
  | left r run bal v w diff seen => exact g.repeated_p pr run bal diff seen
  | right r run bal v w diff seen => exact g.repeated_q pr run bal diff seen
  | three r run distinct =>
    by_cases h : ∀ x z, Joint t x z → colour t.eq x=colour t.eq z
    · exact (HiddenRun.impossible pr (show HiddenRun t i from ⟨g,r,run,distinct,h⟩)).elim
    push Not at h
    obtain ⟨x,z,d,ne⟩ := h
    exact g.three_seen pr run distinct d ne

theorem Least.final_depth (pr : Primes p q) (col : Admissible env.eq S)
    (i : Place N) (hi : i ∈ S) : i.row.l=a ∧ i.row.r=b := by
  obtain ⟨m,hm,min⟩ := exists_min_image S (fun x => x.row.l+x.row.r) ⟨i,hi⟩
  let k : ↥S := ⟨m,hm⟩
  have start : shallow k := min
  have a0 := (l.stage.legal _ hm).left
  have b0 := (l.stage.legal _ hm).right
  have ai := (l.stage.legal _ hi).left
  have bi := (l.stage.legal _ hi).right
  have v : m.row.l+m.row.r ≤ i.row.l+i.row.r := min _ hi
  by_cases left : m.row.l<a
  · by_cases right : m.row.r<b
    · exact (l.interior env k pr start col left right).elim
    exact (l.boundary env k start left (show m.row.r=b by omega)).elim
  by_cases right : m.row.r<b
  · exact (l.swap.boundary env.swap _ (shallow.swap k start) right (show m.row.l=a by omega)).elim
  omega

end OrderFour.Process
