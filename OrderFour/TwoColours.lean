import OrderFour.Majority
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



variable {t} {H : Fin p → Fin q → ℤ}

def patch (eq : N=4*M) (D : Finset (ZMod N)) (c : ZMod 4) :=
  D.filter (fun x => colour eq x=c)

variable (v : Witness t i x z)
include v

omit [Fintype ι] in
theorem Witness.bigger (full : P i=D) (diff : colour t.eq x ≠ colour t.eq z) :
    ∃ c, let U := patch t.eq D c
         U.Nonempty ∧ U.card<D.card ∧ D.card≤2*U.card := by
  let L := patch t.eq D (colour t.eq x)
  let R := patch t.eq D (colour t.eq z)
  have ul : D=L ∪ R := by
    ext y
    simp only [L,R,mem_union,patch,mem_filter]
    exact ⟨fun hy => (v.colours _ (show y ∈ P i by rw [full];exact hy)).imp
      (fun a => ⟨hy,a⟩) (fun a => ⟨hy,a⟩),fun u => u.elim And.left And.left⟩
  have dis : Disjoint L R := disjoint_left.mpr fun _ h1 h2 =>
    diff ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have size := congrArg Finset.card ul
  rw [card_union_of_disjoint dis] at size
  have lm : L.Nonempty := ⟨x,mem_filter.mpr ⟨v.group.2.2 v.hx,rfl⟩⟩
  have rm : R.Nonempty := ⟨z,mem_filter.mpr ⟨v.group.2.2 v.hz,rfl⟩⟩
  have left := card_pos.mpr lm
  have right := card_pos.mpr rm
  rcases Nat.le_total L.card R.card with h|h
  · exact ⟨colour t.eq z,rm,show R.card<D.card by omega,show D.card≤2*R.card by omega⟩
  · exact ⟨colour t.eq x,lm,show L.card<D.card by omega,show D.card≤2*L.card by omega⟩

omit [Fintype ι] in
theorem Witness.component {c : ZMod 4}
    (full : P i=D) (gm : sameGroup t.dep j k D m)
    (proper : P m≠D) (hy : y ∈ patch t.eq D c) (my : y ∈ P m) :
    P m=patch t.eq D c := by
  obtain ⟨dy,cy⟩ := mem_filter.mp hy
  have mono (u) (hu : u ∈ P m) : colour t.eq u=c := by
    by_contra no
    have cover (a) (h : a ∈ D) := v.colours a (show a ∈ P i by rw [full];exact h)
    have ny := cover y dy
    have nu := cover u (gm.2.2 hu)
    apply proper
    refine Subset.antisymm gm.2.2 (fun a ha => (t.saturated_colour gm ha).mpr ?_)
    have np := cover a ha
    have same : colour t.eq a=colour t.eq y ∨ colour t.eq a=colour t.eq u := by grind
    rcases same with h|h
    · rw [h];exact mem_image_of_mem _ my
    · rw [h];exact mem_image_of_mem _ hu
  ext a
  constructor
  · exact fun ha => mem_filter.mpr ⟨gm.2.2 ha,mono _ ha⟩
  intro ha
  obtain ⟨da,ca⟩ := mem_filter.mp ha
  apply (t.saturated_colour gm da).mpr
  rw [ca,← cy]
  exact mem_image_of_mem _ my

theorem Witness.not_whole (red : t.Reduced) (full : P i=D)
    (u : Fin p) (s : Fin q) (abs : panel t i x z u s=0)
    (gm : sameGroup t.dep j k D m) (eq : t.key m=location t i u s) : P m≠D := by
  intro yes
  have wm := v.at_same gm (yes.trans full.symm)
  apply wm.positive red
  rw [eq]
  exact abs

end OrderFour.Advance
