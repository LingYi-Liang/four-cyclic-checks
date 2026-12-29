import OrderFour.IsolatedBalance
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


variable (a0 : OpenCorner g m u v s w')
include a0

omit [Fintype ι] in
theorem OpenCorner.external_counts :
    ∃ l r, ∀ y ∈ Q m,
      EqualCounts (D \ P m) (fun x => digitsOf π x j.rev.val) (score e M y (f l)) ∧
      EqualCounts (D \ P m) (fun x => digitsOf ρ x k.rev.val) (score e M y (f r)) := by
  obtain ⟨l,gl,hl,el⟩ := g.point v s a0.across
  obtain ⟨r,gr,hr,er⟩ := g.point u w' a0.along
  have sat := t.partition.sat m
  obtain ⟨x,hx⟩ := sat.nr
  have dx := a0.group.2.2 hx
  have sa := t.partition.sat l
  have sb := t.partition.sat r
  rw [hl] at sa
  rw [hr] at sb
  have da : Disjoint (Q l) (Q m) := t.partition.disjoint_on_row
    (show x ∈ P l by rw [hl];exact dx) hx (by
      intro same;exact a0.sm (same ▸ hl))
  have db : Disjoint (Q r) (Q m) := t.partition.disjoint_on_row
    (show x ∈ P r by rw [hr];exact dx) hx (by
      intro same;exact a0.sm (same ▸ hr))
  have non : (D \ P m).Nonempty := sdiff_nonempty.mpr (fun h =>
    a0.sm (Subset.antisymm a0.group.2.2 h))
  have sub : D \ P m ⊆ D := sdiff_subset
  have pair := Pairing.signed t.sp t.eq e
  refine ⟨l,r,fun y hy => ?_⟩
  have ey := (t.address a0.group hy).trans a0.key
  have pl := t.near_p sub (w:=f l) (y:=y) ey el a0.ne_p.symm
  have qr := t.near_q sub (w:=f r) (y:=y) ey er a0.ne_q.symm
  exact ⟨pl.uniform non (corr_parts pair sa sat da hy (t.repr _)).2,
    qr.uniform non (corr_parts pair sb sat db hy (t.repr _)).2⟩

omit [Fintype ι] in
theorem OpenCorner.another (mono : ¬mixedColours t m) :
    ∃ x ∈ D \ P m, ∃ z ∈ D \ P m, colour t.eq x≠colour t.eq z := by
  obtain ⟨x,hx⟩ := (t.partition.sat m).nr
  have non : (D \ P m).Nonempty := sdiff_nonempty.mpr (fun h =>
    a0.sm (Subset.antisymm a0.group.2.2 h))
  obtain ⟨y,hy⟩ := non
  by_contra! no
  apply g.many.not_ge
  apply small_palette t.eq (colour t.eq x) (colour t.eq y)
  intro z hz
  by_cases h : z ∈ P m
  · exact Or.inl (by by_contra n;exact mono ⟨z,h,x,hx,n⟩)
  exact Or.inr (no _ (mem_sdiff.mpr ⟨hz,h⟩) y hy)

omit [Fintype ι] in
theorem OpenCorner.outside_pair (pr : Primes p q) (mono : ¬ mixedColours t m)
    (wide : 2<(palette t.eq (Q m)).card) :
    ∃ x ∈ D \ P m, ∃ z ∈ D \ P m, Joint t x z ∧ colour t.eq x=colour t.eq z := by
  obtain ⟨x,hx,z,hz,ne⟩ := a0.another mono
  obtain ⟨a,ha,b,hb,ab⟩ := split_score t.eq t.odd wide ne e
  obtain ⟨r,hr⟩ := (t.partition.sat m).nr
  have cap : (palette t.eq (D \ P m)).card<4 := by
    apply few_outside (x:=r)
    intro w hw same
    exact (mem_sdiff.mp hw).2 ((t.saturated_colour a0.group (mem_sdiff.mp hw).1).mpr
      (by rw [same];exact mem_image_of_mem _ hr))
  obtain ⟨u,hu,iso⟩ := isolate t.eq cap (score e M a b)
    (fun h => flat_score t.eq e a b h) hx hz ab
  obtain ⟨l,k,h⟩ := a0.external_counts
  have p := score_balance t.eq _ (h a ha).1 (h b hb).1 iso
  have q := score_balance t.eq _ (h a ha).2 (h b hb).2 iso
  obtain ⟨y,hy,w,hw,py,qy⟩ := rich_pair (S:=patch t.eq (D \ P m) (colour t.eq u)) pr.odd (pr.odd.trans pr.lt)
    ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩ p q
  obtain ⟨dy,cy⟩ := mem_filter.mp hy
  obtain ⟨dw,cw⟩ := mem_filter.mp hw
  exact ⟨y,dy,w,dw,⟨(mem_sdiff.mp dy).1,(mem_sdiff.mp dw).1,py,qy⟩,cy.trans cw.symm⟩

end OrderFour.Advance
