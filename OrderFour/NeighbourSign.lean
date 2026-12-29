import OrderFour.StrictHalf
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
variable [Fintype ι]


variable {t} (v : Witness t i x z)
include v

theorem Witness.locate (red : t.Reduced) (fixed : uniformSupport t i) {u : Fin p} {w : Fin q}
    (nz : panel t i x z u w≠0) :
    ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u w ∧ P m=P i := by
  obtain ⟨m,g,eq,sub,_⟩ := v.find red (w:=location t i u w) nz
  exact ⟨m,g,eq,fixed m g sub u w eq⟩

omit [Fintype ι] in
theorem Witness.at_same (g : sameGroup t.dep j k D m) (s : P m=P i) :
    Witness t m x z :=
  ⟨g,s ▸ v.hx,s ▸ v.hz,v.l,v.r,fun _ hy => v.colours _ (s ▸ hy)⟩

theorem Witness.twins (red : t.Reduced) (fixed : uniformSupport t i)
    {u u' : Fin p} {w w' : Fin q} (nz : panel t i x z u w≠0)
    (eq : panel t i x z u w=panel t i x z u' w')
    (ne : location t i u w≠location t i u' w') :
    ∃ m n, sameGroup t.dep j k D m ∧ sameGroup t.dep j k D n ∧
      t.key m=location t i u w ∧ t.key n=location t i u' w' ∧
      P m=P i ∧ P n=P i ∧ Disjoint (Q m) (Q n) ∧
      RankOne (vertical M e) (P i) (Q m ∪ Q n) := by
  obtain ⟨m,gm,em,pm⟩ := v.locate red fixed nz
  obtain ⟨n,gn,en,pn⟩ := v.locate red fixed (show panel t i x z u' w'≠0 by rw [← eq];exact nz)
  have vm := v.at_same gm pm
  have diff : m≠n := by rintro rfl;exact ne (em.symm.trans en)
  have dj := t.partition.disjoint_on_row vm.hx (show x ∈ P n by rw [pn];exact v.hx) diff
  have ems : Q m ⊆ matchedSet t m x z := (vm.copy red m gm Subset.rfl rfl).2
  have ens : Q n ⊆ matchedSet t m x z :=
    (vm.copy red n gn (by rw [pn,pm]) (by rw [em,en];exact eq.symm)).2
  refine ⟨m,n,gm,gn,em,en,pm,pn,dj,?_⟩
  rw [← pm]
  have sub := union_subset ems ens
  exact fun _ hx _ hz _ hy _ hw => vm.compatible _ hx _ hz _ (sub hy) _ (sub hw)

theorem Witness.limited {S : Finset (ZMod N)} (red : t.Reduced)
    (fixed : uniformSupport t i) (sub : S ⊆ P i)
    {u u' : Fin p} {w w' : Fin q} (nz : panel t i x z u w≠0)
    (eq : panel t i x z u w=panel t i x z u' w')
    (ne : location t i u w≠location t i u' w')
    (ann : ∀ a ∈ S, ∀ b ∈ S, ∀ y z : ZMod N,
      ((y.val:ZMod (index p q j k))=location t i u w ∨ (y.val:ZMod (index p q j k))=location t i u' w') →
      ((z.val:ZMod (index p q j k))=location t i u w ∨ (z.val:ZMod (index p q j k))=location t i u' w') →
      (↑M:ZMod N) ∣ (a-b)*(y-z)) :
    2*S.card<(P i).card := by
  obtain ⟨m,n,gm,gn,em,en,pm,pn,dj,sig⟩ := v.twins red fixed nz eq ne
  have a := t.partition.sat m
  have b := t.partition.sat n
  rw [pm] at a
  rw [pn] at b
  apply strict_half t.eq t.odd t.sp a b dj sub _ sig
  have loc (y) (hy : y ∈ Q m ∪ Q n) :=
    (mem_union.mp hy).imp (fun m => (t.address gm m).trans em) (fun n => (t.address gn n).trans en)
  apply (rank_iff t.eq t.odd e (fun _ hx _ hz _ hy _ hw => ann _ hx _ hz _ _
    (loc _ hy) (loc _ hw))).mpr
  exact fun _ hx _ hz y hy w hw => sig _ (sub hx) _ (sub hz) y hy w hw

end OrderFour.Advance
