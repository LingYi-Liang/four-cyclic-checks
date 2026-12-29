import OrderFour.WalshMarginal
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


/-- The distribution before changing the origins. The two arms
of the cross use the same row colour. -/
structure HiddenRows (eq : N=4*M) (D : Finset (ZMod N))
    (d : ZMod N → Fin p) (s : ZMod N → Fin q) where
  u : Fin p
  v : Fin q
  c : ZMod 4
  m : ℤ
  l : ℤ
  pm : 0<m
  pl : 0<l
  shape : ∀ r k, digit_count eq D d r k =
    (if r=u then l else 0) + (if k=c then m else 0)
  narrow : ∀ x ∈ D, colour eq x≠c → d x=u ∧ s x=v
  cross : ∀ x ∈ D, d x=u ∨ s x=v
  openArm : ∃ x ∈ D, s x≠v

variable (h : HiddenRun t i)
include h
omit [Fintype ι]

theorem HiddenRun.law (u v : Fin p) (c : ZMod 4) :
    4*(digit_count t.eq D (primary π j) u c-digit_count t.eq D (primary π j) v c) =
      ((D.filter (fun x => primary π j x=u)).card:ℤ)-
        ((D.filter (fun x => primary π j x=v)).card:ℤ) := by
  have := h.distinct.1
  let a : Fin p := ⟨0,by omega⟩
  let b : Fin p := ⟨1,by omega⟩
  let c' : Fin p := ⟨2,by omega⟩
  have d (l n : Fin p) (k : l≠n) :
      colour t.eq (f (h.r l))≠colour t.eq (f (h.r n)) := fun e => k (h.distinct.2 e)
  have cmp (l n) (ne : l≠n) := relative_counts t
    (by rw [(h.run l).2.1];exact h.data.hx) (by rw [(h.run n).2.1];exact h.data.hx)
    (h.run n).2.1 (t.near_p (Subset.refl D) (y:=f (h.r l)) (w:=f (h.r n))
      (h.run l).2.2 (h.run n).2.2 ne)
  have ab : a≠b := by simp [a,b]
  have ac : a≠c' := by simp [a,c']
  have bc : b≠c' := by simp [b,c']
  exact three_counts t.eq t.odd (primary π j) (d a b ab) (d a c' ac) (d b c' bc)
    (cmp _ _ ab) (cmp _ _ ac) (cmp _ _ bc) u v c

theorem HiddenRun.distribution :
    Nonempty (HiddenRows t.eq D (primary π j) (primary ρ k)) := by
  obtain ⟨y,hy,ny,small,cross⟩ := h.corner
  let g := h.data
  let u := primary π j y
  let v := primary ρ k y
  let c := colour t.eq g.x
  let d := primary π j
  let C := digit_count t.eq D d
  have nz : ∃ z ∈ D, d z≠u := by
    by_cases a : d g.x=u
    · exact ⟨g.z,g.hz,fun b => g.left (a.trans b.symm)⟩
    exact ⟨g.x,g.hx,a⟩
  obtain ⟨z,hz,dz⟩ := nz
  have sz : colour t.eq z=c := Classical.byContradiction (fun ne => dz (small z hz ne).1)
  let l := C u (colour t.eq y)
  let m := C (d z) c
  have off (r) (dr : r≠u) (k) (dk : k≠c) : C r k=0 := by
    unfold C digit_count
    have no : ((D.filter (fun x => d x=r)).filter (fun x => colour t.eq x=k))=∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨hw,cw⟩ := mem_filter.mp hw
      obtain ⟨hw,dw⟩ := mem_filter.mp hw
      exact dr (dw.symm.trans (small w hw (fun e => dk (cw.symm.trans e))).1)
    rw [no,card_empty,Int.natCast_zero]
  have pos (x) (hx : x ∈ D) : 0<C (d x) (colour t.eq x) := by
    unfold C digit_count
    exact Int.natCast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩)
  have pm : 0<m := by unfold m;rw [← sz];exact pos z hz
  have pl : 0<l := pos y hy
  refine ⟨⟨u,v,c,m,l,pm,pl,?_,small,cross,?_⟩⟩
  · intro r k
    have eq (r k) : C r k-C (d z) k=C r (colour t.eq y)-C (d z) (colour t.eq y) := by
      have e : 4*(C r k-C (d z) k)=4*(C r (colour t.eq y)-C (d z) (colour t.eq y)) :=
        (h.law r (d z) k).trans (h.law r (d z) (colour t.eq y)).symm
      omega
    have a := eq r k
    rw [off _ dz _ ny] at a
    change C r k=_
    by_cases b : k=c
    · subst k
      by_cases e : r=u
      · subst r;rw [if_pos rfl,if_pos rfl];unfold m l;omega
      rw [if_neg e,if_pos rfl,zero_add]
      rw [off _ e _ ny] at a;unfold m;omega
    rw [if_neg b,add_zero]
    rw [off _ dz _ b] at a
    by_cases e : r=u
    · subst r;rw [if_pos rfl];unfold l;omega
    rw [if_neg e,off _ e _ b]
  · by_cases a : primary ρ k g.x=v
    · exact ⟨g.z,g.hz,fun b => g.right (a.trans b.symm)⟩
    exact ⟨g.x,g.hx,a⟩

end OrderFour.Advance
