import OrderFour.ConstantMinority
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




variable {v : Fin p} {w' : Fin q} {g : ManyColours t i}

/-- The off-diagonal position (u,s) and two whole neighbours
(v,s) and (u,w). The fourth position is then off-diagonal. -/
structure OpenCorner (g : ManyColours t i) (m : ι) (u v : Fin p) (s w : Fin q) : Prop where
  group : sameGroup t.dep j k D m
  key : t.key m=location t i u s
  blank : g.row u ≠ g.col s
  across : g.row v = g.col s
  along : g.row u = g.col w

variable (a0 : OpenCorner g m u v s w')

omit [Fintype ι] [NeZero N] [NeZero p] [NeZero q] in
theorem large_class (U : Finset (ZMod N)) (eq : N=4*M)
    (nonempty : U.Nonempty) (cap : (palette eq U).card≤2) :
    ∃ x ∈ U, U.card≤2*(patch eq U (colour eq x)).card := by
  obtain ⟨x,hx⟩ := nonempty
  by_cases other : ∃ y ∈ U, colour eq x≠colour eq y
  · obtain ⟨y,hy,ne⟩ := other
    have sub : U ⊆ patch eq U (colour eq x) ∪ patch eq U (colour eq y) :=
      fun a ha => mem_union.mpr ((cover_two hx hy ne cap _ ha).imp
        (fun l => mem_filter.mpr ⟨ha,l⟩) (fun r => mem_filter.mpr ⟨ha,r⟩))
    have n := (card_le_card sub).trans (card_union_le _ _)
    by_cases h : U.card≤2*(patch eq U (colour eq x)).card
    · exact ⟨x,hx,h⟩
    exact ⟨y,hy,by omega⟩
  push Not at other
  have eq : patch eq U (colour eq x)=U :=
    filter_true_of_mem (fun y hy => (other y hy).symm)
  exact ⟨x,hx,by rw [eq];omega⟩

include a0
omit [Fintype ι] in
theorem OpenCorner.ne_p : v≠u := fun h => a0.blank (h ▸ a0.across)

omit [Fintype ι] in
theorem OpenCorner.ne_q : w'≠s := fun h => a0.blank (h ▸ a0.along)

omit [Fintype ι] in
theorem OpenCorner.near_empty : ¬ Present t (location t i u s) :=
  fun p => a0.blank ((g.present _ _).mp p)

omit [Fintype ι] in
theorem OpenCorner.far_empty : ¬ Present t (location t i v w') :=
  fun p => a0.blank (a0.along.trans (((g.present _ _).mp p).symm.trans a0.across))

omit [Fintype ι] in
theorem OpenCorner.sm : P m≠D := fun eq => a0.near_empty ⟨m,a0.group,eq,a0.key⟩

omit [Fintype ι] in
theorem OpenCorner.witness :
    ∃ x ∈ P m, ∃ z ∈ P m, Joint t x z ∧ colour t.eq x=colour t.eq z := by
  obtain ⟨l,gl,hl,el⟩ := g.point v s a0.across
  obtain ⟨r,gr,hr,er⟩ := g.point u w' a0.along
  obtain ⟨odd,cap⟩ := t.proper a0.group a0.sm
  obtain ⟨x,hx,big⟩ := large_class _ t.eq (t.partition.sat m).nr cap
  have dx := a0.group.2.2 hx
  have pLaw := relative_counts t (show x ∈ P l by rw [hl];exact dx) hx rfl
    (t.near_p a0.group.2.2 (y:=f l) (w:=f m) el a0.key a0.ne_p)
  have qLaw := relative_counts_q t (show x ∈ P r by rw [hr];exact dx) hx rfl
    (t.near_q a0.group.2.2 (y:=f r) (w:=f m) er a0.key a0.ne_q)
  obtain ⟨y,hy,yx⟩ := majority_moves t.hp.one_lt t _ odd pLaw big
  obtain ⟨w,hw,wx⟩ := majority_moves t.hq.one_lt t _ odd qLaw big
  have x0 : x ∈ patch t.eq (P m) (colour t.eq x) := mem_filter.mpr ⟨hx,rfl⟩
  obtain ⟨a,ha,b,hb,d,e⟩ := cross_pair (fun x => digitsOf π x j.rev.val)
    (fun x => digitsOf ρ x k.rev.val) y x w x hy x0 hw x0 yx wx
  obtain ⟨ma,ca⟩ := mem_filter.mp ha
  obtain ⟨mb,cb⟩ := mem_filter.mp hb
  exact ⟨a,ma,b,mb,⟨a0.group.2.2 ma,a0.group.2.2 mb,d,e⟩,ca.trans cb.symm⟩

end OrderFour.Advance
