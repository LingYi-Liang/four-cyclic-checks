import OrderFour.WholeLines
import OrderFour.ThreeLabels
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {a' b' : ZMod N}

theorem test_variation (eq : N=4*M) (odd : Odd M) (e : Bool)
    (large : 2<(palette eq D).card) (diff : colour eq y ≠ colour eq w) :
    ∃ x ∈ D, ∃ z ∈ D, contrast M e x z y≠contrast M e x z w := by
  by_contra! no
  have non : D.Nonempty := by
    by_contra bad
    simp [palette,not_nonempty_iff_eq_empty.mp bad] at large
  obtain ⟨x,hx⟩ := non
  have other : ∃ z ∈ D, colour eq x≠colour eq z := by
    by_contra! same
    exact large.not_ge (small_palette eq (colour eq x) (colour eq x) (fun _ h =>
      Or.inl (same _ h).symm))
  obtain ⟨z,hz,dz⟩ := other
  apply large.not_ge
  apply small_palette eq (colour eq x) (colour eq z)
  intro u hu
  by_contra! bad
  exact diff (three_labels eq odd dz bad.1.symm bad.2.symm (no _ hx _ hz) (no _ hx _ hu))

omit [NeZero N] in
theorem weighted_split (w : ZMod N → ℤ) (sign : ∀ x, w x=1 ∨ w x= -1)
    (d : ZMod N → Fin p) (all : Balanced D d) (signed : EqualCounts D d w) :
    Balanced (D.filter (fun a => w a=1)) d ∧ Balanced (D.filter fun a => w a≠1) d := by
  have ne : (1:ℤ) ≠ -1 := by decide
  apply classes all signed _ (filter_union_filter_not_eq _ _).symm ne
  · exact fun _ hx => (mem_filter.mp hx).2
  · exact fun a ha => (sign a).resolve_left (mem_filter.mp ha).2
  exact disjoint_left.mpr fun _ h k => (mem_filter.mp k).2 (mem_filter.mp h).2

theorem detect (eq : N=4*M) (odd : Odd M) (large : 2<(palette eq D).card)
    (hp : 2<p) (d : ZMod N → Fin p) (s : ZMod N → Fin q)
    (hx : x ∈ D) (hz : z ∈ D) (ne : s x≠s z) (base : Balanced D d)
    (signed : EqualCounts D d (fun u => colourSign M e u y*colourSign M e u w))
    (diff : colour eq y≠colour eq w) :
    ∃ a ∈ D, ∃ b ∈ D, d a≠d b ∧ s a≠s b ∧
      contrast M e a b y≠contrast M e a b w := by
  let r := fun u => colourSign M e u y*colourSign M e u w
  let S := D.filter fun a => r a=1
  let T := D.filter fun a => r a≠1
  have sign (x) : r x=1 ∨ r x= -1 := by unfold r colourSign;split_ifs <;> norm_num
  have bs := weighted_split r sign d base signed
  obtain ⟨u,hu,v,hv,dif⟩ := test_variation eq odd e large diff
  have k : r u ≠ r v := fun h => dif ((compare_sign _ _).mpr h)
  have sn : S.Nonempty := by
    have := sign u
    have := sign v
    rcases show r u=1 ∨ r v=1 by omega with h|h
    · exact ⟨u,mem_filter.mpr ⟨hu,h⟩⟩
    · exact ⟨v,mem_filter.mpr ⟨hv,h⟩⟩
  have tn : T.Nonempty := by
    by_cases h : r u=1
    · exact ⟨v,mem_filter.mpr ⟨hv,fun e => k (h.trans e.symm)⟩⟩
    · exact ⟨u,mem_filter.mpr ⟨hu,h⟩⟩
  by_contra! fail
  have no (a) (ha : a ∈ S) (b) (hb : b ∈ T) (dd : d a≠d b) : s a=s b := by
    obtain ⟨ma,ca⟩ := mem_filter.mp ha
    obtain ⟨mb,cb⟩ := mem_filter.mp hb
    by_contra n
    exact cb (((compare_sign _ _).mp (fail a ma b mb dd n)).symm.trans ca)
  obtain ⟨i,h⟩ := forced_fixed bs.1 bs.2 sn tn hp no
  have un : S ∪ T=D := filter_union_filter_not_eq _ _
  change ∀ z ∈ S ∪ T, s z=i at h
  rw [un] at h
  exact ne ((h _ hx).trans (h _ hz).symm)

end OrderFour.Advance
