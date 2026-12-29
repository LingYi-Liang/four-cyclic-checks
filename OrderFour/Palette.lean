import OrderFour.Interior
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


def palette {N M : ℕ} (eq : N=4*M) (D : Finset (ZMod N)) := D.image (colour eq)

omit [NeZero N] [NeZero p] [NeZero q] in
theorem small_palette (eq : N=4*M) (a b : ZMod 4)
    (all : ∀ x ∈ D, colour eq x=a ∨ colour eq x=b) : (palette eq D).card≤2 := by
  have sub : palette eq D ⊆ {a,b} := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    simpa only [mem_insert,mem_singleton] using all x hx
  exact (card_le_card sub).trans card_le_two

omit [NeZero p] [NeZero q] in
theorem many (eq : N=4*M) (rank : RankOne (twisted (shearPhase e)) D T)
    (big : 2 < (palette eq D).card) (hy : y ∈ T) (hw : w ∈ T) :
    colour eq y=colour eq w := by
  by_contra diff
  have rev := rank.reverse
  rw [transpose_shear] at rev
  have non : D.Nonempty := by
    by_contra m
    simp [palette,Finset.not_nonempty_iff_eq_empty.mp m] at big
  obtain ⟨x,hx⟩ := non
  have hit : ∃ z ∈ D, colour eq x≠colour eq z := by
    by_contra! h
    exact big.not_ge (small_palette eq (colour eq x) (colour eq x)
      (fun u hu => Or.inl (h u hu).symm))
  obtain ⟨z,hz,ne⟩ := hit
  apply big.not_ge
  apply small_palette eq (colour eq x) (colour eq z)
  intro u hu
  by_cases same : colour eq x=colour eq u
  · exact Or.inl same.symm
  exact Or.inr (two_colours _ _ _ _ _ diff ne same (rev.compatible eq hy hw hx hz)
    (rev.compatible eq hy hw hx hu) (rev.compatible eq hy hw hz hu)).symm

include t
omit [NeZero p] [NeZero q] in
theorem Interior.saturated_colour (g : sameGroup t.dep j k D i) (hz : z ∈ D) :
    z ∈ P i ↔ colour t.eq z ∈ palette t.eq (P i) := by
  refine ⟨fun m => mem_image_of_mem _ m,fun h => ?_⟩
  obtain ⟨x,hx,same⟩ := mem_image.mp h
  exact same_class t.sp t.eq t.odd (t.partition.sat i) g.2.2 t.sub
    (fun _ hx _ hz _ hy _ hw => t.divisor g hx hz hy hw) hx hz same.symm

omit [NeZero p] [NeZero q] in
theorem Interior.proper (g : sameGroup t.dep j k D i) (notWhole : P i≠D) :
    (P i).card%2=1 ∧ (palette t.eq (P i)).card≤2 := by
  obtain ⟨x,z,h⟩ := proper_colours t.sp t.eq t.odd (t.partition.sat i) g.2.2 t.sub
    (fun _ hx _ hz _ hy _ hw => t.divisor g hx hz hy hw) notWhole
  exact ⟨(t.shape i g).resolve_right notWhole,small_palette _ _ _ h⟩

omit [NeZero p] [NeZero q] in
theorem Interior.original (big : 2 < (palette t.eq D).card) (full : P i=D) :
    Saturated A B (fun x y => ZMod.stdAddChar (x*y)) D (Q i) := by
  have h := t.partition.sat i
  rw [full] at h
  refine ⟨h.rows,h.cols,h.nr,h.nt,?_,h.size⟩
  intro x hx z hz y hy w hw
  have col := many t.eq h.rank big hy hw
  have low : lowBit y=lowBit w := by rw [← colour_low t.eq,col,colour_low t.eq]
  have c := (cross_eq e (Or.inr low)).mp (h.rank _ hx _ hz _ hy _ hw)
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,
    show x*y+z*w=x*w+z*y by
      rw [← sub_eq_zero,show x*y+z*w-(x*w+z*y)=(x-z)*(y-w) by ring,c]]

end OrderFour.Advance
