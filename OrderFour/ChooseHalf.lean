import OrderFour.SingleMove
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






open Changes
variable {t} {r s : ZMod N → Bool}

omit [NeZero p] [NeZero q] in
theorem pair_values (x z y : ZMod N) (M : ℕ) (e : Bool) :
    contrast M e x z y=1 ∨ contrast M e x z y= -1 := by
  unfold contrast colourSign
  split_ifs <;> norm_num

omit [NeZero p] [NeZero q] in
theorem equal_tone (t : Interior M A B D e P Q f π ρ j k)
    (g : Switch M A B e D T r s) (hx : x ∈ D) (hz : z ∈ D)
    (hy : y ∈ T) (hw : w ∈ T) (split : r x ≠ r z) :
    contrast M e x z y = contrast M e x z w ↔ s y=s w := by
  unfold contrast
  rw [← vertical_cross t.eq t.odd,← on_label t.eq t.odd e (g.sub x hx z hz y hy w hw)]
  constructor
  · exact fun h => Classical.byContradiction (fun n => g.distinct t.sp t.eq hx hz hy hw split n h)
  · intro eq
    exact (g.cols (s w)).rank _ hx _ hz _ (mem_filter.mpr ⟨hy,eq⟩) _ (mem_filter.mpr ⟨hw,rfl⟩)

variable (v : Witness t i x z)
include v

theorem Witness.opposite (g : Switch M A B e D T r s) (full : P i=D) :
    r x≠r z := by
  intro same
  obtain ⟨a,ha⟩ := (g.rows (!(r x))).nr
  obtain ⟨ma,eq⟩ := mem_filter.mp ha
  have colours := v.colours a (show a ∈ P i by rw [full];exact ma)
  have true_eq : r a=r x := by
    rcases colours with h|h
    · exact g.same_colour t.sp t.eq t.odd ma (v.group.2.2 v.hx) h
    exact (g.same_colour t.sp t.eq t.odd ma (v.group.2.2 v.hz) h).trans same.symm
  simp [true_eq] at eq

theorem Witness.pick (g : Switch M A B e D T r s) (full : P i=D) :
    ∃ l, half T s l ⊆ matchedSet t i x z := by
  have opp := v.opposite g full
  have ex (l : Bool) : ∃ y ∈ T, s y=l := by
    obtain ⟨u,m⟩ := (g.cols l).nt
    exact ⟨u,mem_filter.mp m⟩
  obtain ⟨y,my,ey⟩ := ex false
  obtain ⟨w,mw,ew⟩ := ex true
  have rel (a) (ma : a ∈ T) (b) (mb : b ∈ T) :=
    equal_tone t g (v.group.2.2 v.hx) (v.group.2.2 v.hz) ma mb opp
  have diff : contrast M e x z y ≠ contrast M e x z w := by
    rw [Ne,rel y my w mw,ey,ew];decide
  have hit : ∃ u ∈ T, contrast M e x z u=contrast M e x z (f i) := by
    have a := pair_values x z y M e
    have b := pair_values x z w M e
    have c := pair_values x z (f i) M e
    by_cases good : contrast M e x z y=contrast M e x z (f i)
    · exact ⟨y,my,good⟩
    exact ⟨w,mw,by omega⟩
  obtain ⟨u,mu,sol⟩ := hit
  refine ⟨s u,fun a ha => ?_⟩
  obtain ⟨mem,eq⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨(g.rows false).cols mem,((rel a mem u mu).mpr eq).trans sol⟩

end OrderFour.Advance
