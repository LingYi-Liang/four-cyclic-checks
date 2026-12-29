import OrderFour.Cover
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}

omit [NeZero p] in
theorem Plan.selfPass (P : Plan X p) (x : X) (d : ℕ) :
    P.pass d x (fun w => P.seq x w.length) := by
  intro i _
  simp only [prefix_length]

def setAt (t : Word p → Fin p) (d : ℕ) (i : Fin p) (w : Word p) : Fin p :=
  if w.length = d then i else t w

omit [NeZero p] in
theorem pass_set {x : X} (t : Word p → Fin p) (i : Fin p) :
    P.pass d x (setAt t d i) ↔
      (d ∈ P.marks x → i = P.seq x d) ∧ P.pass (d+1) x t := by
  constructor
  · intro h
    constructor
    · intro sel
      simpa only [setAt,prefix_length,if_true] using h d (mem_filter.mpr ⟨sel,le_rfl⟩)
    · intro j hj
      obtain ⟨hj,jd⟩ := mem_filter.mp hj
      have e := h j (mem_filter.mpr ⟨hj,by omega⟩)
      simpa [setAt,show j ≠ d by omega] using e
  · rintro ⟨ha,hb⟩ j hj
    obtain ⟨hj,jd⟩ := mem_filter.mp hj
    rcases eq_or_lt_of_le jd with rfl|lt
    · simp [setAt,ha hj]
    · simpa [setAt,lt.ne'] using hb j (mem_filter.mpr ⟨hj,lt⟩)

omit [NeZero p] in
theorem pass_skip {x : X} (h : d ∉ P.marks x) (t : Word p → Fin p) :
    P.pass d x t ↔ P.pass (d+1) x t := by
  have eq : P.tail d x = P.tail (d+1) x := by
    ext i
    simp only [Plan.tail,mem_filter]
    by_cases e : i=d
    · simp [e,h]
    · rw [show d ≤ i ↔ d+1 ≤ i by omega]
  unfold Plan.pass
  rw [eq]

omit [NeZero p] in
theorem Plan.common {x y : X} (ne : ¬P.clash d x y) :
    ∃ t, P.pass d x t ∧ P.pass d y t := by
  let t := fun w : Word p =>
    if w ∈ P.parents d x then P.seq x w.length else P.seq y w.length
  refine ⟨t,?_,?_⟩
  · intro i hi
    simp only [t,show prefixOf (P.seq x) i ∈ P.parents d x from mem_image_of_mem _ hi,
      if_true,prefix_length]
  · intro i hi
    simp only [t,prefix_length]
    split
    next h =>
      obtain ⟨j,hj,e⟩ := mem_image.mp h
      have ji : j=i := by simpa using congrArg List.length e
      subst j
      by_contra neq
      exact ne ⟨i,hj,hi,e,neq⟩
    next => rfl

omit [NeZero p] in
theorem prefix_agree {x y : Atoms.Stream p} {i j : ℕ} (eq : prefixOf x j = prefixOf y j)
    (lt : i<j) : x i = y i := by
  have hx := prefix_suffix x (show i+1 ≤ j from lt)
  rw [eq] at hx
  have hy := prefix_suffix y (show i+1 ≤ j from lt)
  have pre : prefixOf x (i+1) = prefixOf y (i+1) := by
    have e1 := List.suffix_iff_eq_drop.mp hx
    have e2 := List.suffix_iff_eq_drop.mp hy
    simp only [prefix_length] at e1 e2
    exact e1.trans e2.symm
  exact (List.cons.inj pre).1

omit [NeZero p] in
theorem ExactOne.clash (h : ExactOne P s d) {x y} (hx : x ∈ s) (hy : y ∈ s)
    (ne : x ≠ y) : P.clash d x y := by
  by_contra bad
  obtain ⟨t,u,v⟩ := Plan.common bad
  exact ne ((h t).unique ⟨hx,u⟩ ⟨hy,v⟩)

omit [NeZero p] in
theorem ExactOne.if_skip (h : ExactOne P s d) {x} (hx : x ∈ s)
    (sk : d ∉ P.marks x) : ∀ y ∈ s, P.seq x d = P.seq y d := by
  intro y hy
  by_contra diff
  obtain ⟨i,hi,_,e,_⟩ := h.clash hx hy (fun a => diff (a ▸ rfl))
  obtain ⟨hi,le⟩ := mem_filter.mp hi
  rcases eq_or_lt_of_le le with eq|lt
  · exact sk (eq.symm ▸ hi)
  · exact diff (prefix_agree e lt)

omit [NeZero p] in
theorem ExactOne.fixed (h : ExactOne P s d) (hp : 2 ≤ p)
    {j} (fix : ∀ x ∈ s, P.seq x d = j) : ∀ x ∈ s, d ∉ P.marks x := by
  intro x hx sel
  obtain ⟨i,ne⟩ : ∃ i : Fin p, i ≠ j := by
    by_cases e : j.val=0
    · exact ⟨⟨1,by omega⟩,fun t => by have := congrArg Fin.val t; simp [e] at this⟩
    · exact ⟨⟨0,by omega⟩,fun t => e (congrArg Fin.val t.symm)⟩
  let t := fun w : Word p => P.seq x w.length
  obtain ⟨y,⟨hy,hit⟩,_⟩ := h (setAt t d i)
  obtain ⟨hy1,hy2⟩ := (pass_set _ _).mp hit
  have ns : d ∉ P.marks y := fun s => ne ((hy1 s).trans (fix y hy))
  have eq := (h t).unique ⟨hx,P.selfPass _ _⟩ ⟨hy,(pass_skip ns _).mpr hy2⟩
  exact ns (eq ▸ sel)

omit [NeZero p] in
theorem ExactOne.dichotomy (h : ExactOne P s d) (hp : 2 ≤ p) :
    (∀ x ∈ s, d ∈ P.marks x) ∨
      ∃ i, ∀ x ∈ s, d ∉ P.marks x ∧ P.seq x d = i := by
  by_cases all : ∀ x ∈ s, d ∈ P.marks x
  · exact Or.inl all
  push Not at all
  obtain ⟨x,hx,sk⟩ := all
  have fixed := fun y hy => (h.if_skip hx sk y hy).symm
  exact Or.inr ⟨_,fun y hy => ⟨h.fixed hp fixed y hy,fixed y hy⟩⟩

end OrderFour.Selections
