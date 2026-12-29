import OrderFour.Overlapping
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

omit [NeZero p] [NeZero q] in
theorem contained_pair (gi : sameGroup t.dep j k D i)
    (gm : sameGroup t.dep j k D m) (proper : P m≠D) (sub : P i ⊆ P m)
    (hx : x ∈ P i) (hz : z ∈ P i) (diff : colour t.eq x≠colour t.eq z) :
    P m=P i := by
  have cap := (t.proper gm proper).2
  have both := cover_two (sub hx) (sub hz) diff cap
  refine Subset.antisymm ?_ sub
  intro y hy
  apply (t.saturated_colour gi (gm.2.2 hy)).mpr
  rcases both y hy with e|e
  · rw [e];exact mem_image_of_mem _ hx
  · rw [e];exact mem_image_of_mem _ hz

omit [NeZero p] [NeZero q] in
theorem proper_parts (gi : sameGroup t.dep j k D i) (gm : sameGroup t.dep j k D m)
    (si : P i≠D) (sm : P m≠D) (ne : P i≠P m)
    (hx : x ∈ P i) (hz : z ∈ P i) (diff : colour t.eq x≠colour t.eq z)
    (mx : x ∈ P m) :
    (P i ∩ P m)=patch t.eq (P i) (colour t.eq x) ∧
      P i \ P m=patch t.eq (P i) (colour t.eq z) := by
  have cover := cover_two hx hz diff (t.proper gi si).2
  have incl (u) (hu : u ∈ P i) (v) (hv : v ∈ P m) (eq : colour t.eq u=colour t.eq v) :
      u ∈ P m := by
    apply (t.saturated_colour gm (gi.2.2 hu)).mpr
    rw [eq];exact mem_image_of_mem _ hv
  have miss : z ∉ P m := by
    intro mz
    apply ne
    symm
    apply contained_pair gi gm sm _ hx hz diff
    intro u hu
    exact (cover u hu).elim (incl u hu _ mx) (incl u hu _ mz)
  have only (u) (hu : u ∈ P i) (mu : u ∈ P m) : colour t.eq u=colour t.eq x :=
    (cover u hu).resolve_right fun eq => miss (incl z hz u mu eq.symm)
  constructor
  · ext u
    rw [mem_inter,patch,mem_filter]
    exact and_congr_right fun hu => ⟨only u hu,incl u hu x mx⟩
  · ext u
    rw [mem_sdiff,patch,mem_filter]
    exact and_congr_right fun hu => ⟨fun no => (cover u hu).resolve_left (fun eq =>
      no (incl u hu x mx eq)),fun eq mu => diff ((only u hu mu).symm.trans eq)⟩

omit [NeZero p] [NeZero q] in
theorem proper_uniform {q' a' b' c r : ℕ} [NeZero c] {π' : ZMod N →+* ZMod (c^a')}
    {j' : Fin a'} (gi : sameGroup t.dep j k D i) (gm : sameGroup t.dep j k D m)
    (si : P i≠D) (sm : P m≠D) (ne : P i≠P m)
    (hx : x ∈ P i) (hz : z ∈ P i) (diff : colour t.eq x≠colour t.eq z)
    (mx : x ∈ P m)
    (axis : Aligned M q' b' r (P i) π' j' (f m) (f i)) :
    Balanced (patch t.eq (P i) (colour t.eq x)) (fun x => digitsOf π' x j'.rev.val) ∧
      Balanced (patch t.eq (P i) (colour t.eq z)) (fun x => digitsOf π' x j'.rev.val) := by
  obtain ⟨a,b⟩ := proper_parts gi gm si sm ne hx hz diff mx
  rw [← a,← b]
  have dj := t.partition.disjoint_on_row hx mx (show i≠m by rintro rfl;exact ne rfl)
  apply both_pieces axis t.sp (t.partition.sat i) (t.partition.sat m) dj (t.repr _) (t.repr _)
  · rw [a]
    exact fun _ u _ v => (mem_filter.mp u).2.trans (mem_filter.mp v).2.symm
  · rw [b]
    exact fun _ u _ v => (mem_filter.mp u).2.trans (mem_filter.mp v).2.symm

end OrderFour.Advance
