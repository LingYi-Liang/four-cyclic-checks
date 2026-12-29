import OrderFour.QuietLine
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





variable {t} [Fintype ι] (v : Quiet t i x z y) (red : t.Reduced)

include v
omit [Fintype ι] in
theorem Quiet.selected (gm : sameGroup t.dep j k D m) (pm : P m=D)
    (same : contrast M e x y (f m) = contrast M e x y (f i)) :
    Q m ⊆ matchedSet t i x y := by
  intro u hu
  have profile := t.relative gm
  rw [pm] at profile
  have r := (vertical_cross t.eq t.odd e x y u (f m)).mp
    (profile _ v.hx _ v.hy _ hu _ (t.repr m))
  exact mem_filter.mpr ⟨(t.partition.sat m).cols hu,r.trans same⟩

omit [Fintype ι] in
theorem Quiet.compatible : RankOne (vertical M e) (P i) (matchedSet t i x y) := by
  rw [v.full]
  exact selected_profile t.eq t.odd e v.covers (fun _ h => (mem_filter.mp h).2)

include red
theorem Quiet.move (hp : 2<p) (hq : 2<q) : Move M A B D e P Q i π ρ j k := by
  have : NeZero (index p q j k) := ⟨mul_ne_zero (pow_ne_zero _ t.hp.ne_zero)
    (pow_ne_zero _ t.hq.ne_zero)⟩
  let n := index p q j k
  let r := fun a => digitsOf π a j.rev.val
  let s := fun a => digitsOf ρ a k.rev.val
  right;right
  rcases v.occupation red hp hq with p0|q0
  · left
    choose g G L U using fun u => v.low red _ _ (p0 u)
    have first : g 0=i := red _ (G _) (U _) _ v.group v.full
      (by simpa [location] using L 0)
    have eq := v.rigid hp r s v.right
      (fun a ha b hb diff => (v.no_pair a ha b hb).resolve_left diff)
      (fun u => f (g u)) (by
        intro a b ab
        exact relative_counts t (by rw [U];exact v.hx) (by rw [U];exact v.hx) (U b)
          (t.near_p (Subset.refl D) (y:=f (g a)) (w:=f (g b)) (L a) (L b) ab))
    refine local_line (m:=k.val+1) t.hp t.cop (n:=n) (L:=t.key i) rfl π v.group.2.2
      ?_ ?_ t.repr t.partition.sat ?_ v.compatible
    · exact fun _ hy _ hz => common_prefix π t.first j.rev.isLt.le
        (t.parent (v.group.2.2 hy) (v.group.2.2 hz)).1
    · exact fun _ hy _ hz => (t.parent (v.group.2.2 hy) (v.group.2.2 hz)).2.before
        (by rw [Fin.val_rev])
    · intro u
      have same := eq u 0
      rw [first] at same
      refine ⟨g u,(U u).trans v.full.symm,v.selected (G _) (U _) same,
        fun e => e ▸ first,fun a ha => ?_⟩
      simpa only [location,Fin.val_zero,zero_smul,add_zero,n] using
        (t.address (G _) ha).trans (L u)
  · right
    choose g G L U using fun u => v.low red _ _ (q0 u)
    have first : g 0=i := red _ (G _) (U _) _ v.group v.full
      (by simpa [location] using L 0)
    have eq := v.rigid hq s r v.left
      (fun a ha b hb diff => (v.no_pair a ha b hb).resolve_right diff)
      (fun u => f (g u)) (by
        intro a b ab
        exact relative_counts_q t (by rw [U];exact v.hx) (by rw [U];exact v.hx) (U b)
          (t.near_q (Subset.refl D) (y:=f (g a)) (w:=f (g b)) (L a) (L b) ab))
    refine local_line (m:=j.val+1) t.hq t.cop.symm (n:=n) (L:=t.key i) (mul_comm _ _) ρ v.group.2.2
      ?_ ?_ t.repr t.partition.sat ?_ v.compatible
    · exact fun _ hy _ hz => common_prefix ρ t.second k.rev.isLt.le
        (t.parent (v.group.2.2 hy) (v.group.2.2 hz)).2
    · exact fun _ hy _ hz => (t.parent (v.group.2.2 hy) (v.group.2.2 hz)).1.before
        (by rw [Fin.val_rev])
    · intro u
      have same := eq u 0
      rw [first] at same
      refine ⟨g u,(U u).trans v.full.symm,v.selected (G _) (U _) same,
        fun e => e ▸ first,fun a ha => ?_⟩
      simpa only [location,Fin.val_zero,zero_smul,add_zero,n] using
        (t.address (G _) ha).trans (L u)

end OrderFour.Advance
