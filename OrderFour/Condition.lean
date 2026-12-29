import OrderFour.OneAxis
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}

omit [NeZero p] in
theorem tail_next (P : Plan X p) (x : X) (d : ℕ) :
    P.tail (d+1) x = (P.tail d x).erase d := by
  ext i
  simp only [Plan.tail,mem_erase,mem_filter]
  constructor
  · exact fun h => ⟨by omega,h.1,by omega⟩
  · exact fun h => ⟨h.2.1,by omega⟩

omit [NeZero p] in
theorem tail_number (P : Plan X p) (x : X) (d : ℕ) :
    (P.tail (d+1) x).card = (P.tail d x).card - if d ∈ P.marks x then 1 else 0 := by
  rw [tail_next]
  split
  next h => exact card_erase_of_mem (mem_filter.mpr ⟨h,le_rfl⟩)
  next h => rw [erase_eq_of_notMem (by simp [Plan.tail,h]),Nat.sub_zero]

def child (P : Plan X p) (s : Finset X) (d : ℕ) (i : Fin p) :=
  s.filter fun x => P.seq x d = i

def node (P : Plan X p) (s : Finset X) (w : Word p) :=
  s.filter fun x => Fits w (P.seq x)

omit [NeZero p] in
theorem node_cons (P : Plan X p) (s : Finset X) (w : Word p) (i : Fin p) :
    node P s (i::w) = child P (node P s w) w.length i := by
  ext x
  rw [node,child,node,mem_filter,mem_filter,mem_filter,fits_cons,and_assoc]

omit [NeZero p] in
theorem ExactOne.branch (h : ExactOne P s d) (all : ∀ x ∈ s, d ∈ P.marks x)
    (i : Fin p) : ExactOne P (child P s d i) (d+1) := by
  intro t
  obtain ⟨x,⟨hx,tx⟩,eq⟩ := h (setAt t d i)
  obtain ⟨ha,hb⟩ := (pass_set _ _).mp tx
  refine ⟨x,⟨mem_filter.mpr ⟨hx,(ha (all x hx)).symm⟩,hb⟩,?_⟩
  rintro y ⟨hy,ty⟩
  have z := mem_filter.mp hy
  exact eq _ ⟨z.1,(pass_set _ _).mpr ⟨fun _ => z.2.symm,ty⟩⟩

omit [NeZero p] in
theorem ExactOne.skip (h : ExactOne P s d) (all : ∀ x ∈ s, d ∉ P.marks x) :
    ExactOne P s (d+1) := by
  intro t
  obtain ⟨x,⟨hx,tx⟩,eq⟩ := h t
  exact ⟨x,⟨hx,(pass_skip (all x hx) t).mp tx⟩,
    fun y hy => eq _ ⟨hy.1,(pass_skip (all y hy.1) t).mpr hy.2⟩⟩

def GoodOne (P : Plan X p) (s : Finset X) (d : ℕ) :=
  ExactOne P s d ∧ ∃ u, ∀ x ∈ s, (P.tail d x).card=u

omit [NeZero p] in
theorem fixedChild {i : Fin p} (fix : ∀ x ∈ s, P.seq x d = i) (j : Fin p) :
    child P s d j = if i=j then s else ∅ := by
  split
  next h =>
    apply filter_true_of_mem
    exact fun x hx => (fix x hx).trans h
  next h =>
    apply filter_false_of_mem
    exact fun x hx he => h ((fix x hx).symm.trans he)

omit [NeZero p] in
theorem GoodOne.next (hp : 2 ≤ p) (g : GoodOne P s d) (i : Fin p)
    (ne : (child P s d i).Nonempty) : GoodOne P (child P s d i) (d+1) := by
  obtain ⟨h,u,sz⟩ := g
  rcases h.dichotomy hp with act|⟨j,sk⟩
  · refine ⟨h.branch act i,u-1,fun x hx => ?_⟩
    have hs := (mem_filter.mp hx).1
    rw [tail_number,if_pos (act _ hs),sz x hs]
  · have e := fixedChild (fun x hx => (sk x hx).2) i
    split at e
    · rw [e]
      exact ⟨h.skip (fun x hx => (sk x hx).1),u,
        fun x hx => by rw [tail_number,if_neg (sk x hx).1,Nat.sub_zero,sz _ hx]⟩
    · exact (ne.ne_empty e).elim

theorem GoodOne.step (hp : 2 ≤ p) (g : GoodOne P s d) :
    (∀ i, s.card=p*(child P s d i).card) ∨
    (∃ j, ∀ i, (child P s d i).card=if j=i then s.card else 0) := by
  obtain ⟨h,u,sz⟩ := g
  rcases h.dichotomy hp with act|⟨j,sk⟩
  · left
    intro i
    obtain ⟨x,⟨hx,_⟩,_⟩ := h (fun _ => 0)
    have pos : 0 < u := by
      rw [← sz x hx]
      exact card_pos.mpr ⟨d,mem_filter.mpr ⟨act _ hx,le_rfl⟩⟩
    have f : ∀ z ∈ child P s d i, (P.tail (d+1) z).card=u-1 := by
      intro z hz
      have hs := (mem_filter.mp hz).1
      rw [tail_number,if_pos (act _ hs),sz z hs]
    rw [h.size sz,(h.branch act i).size f,← pow_succ',Nat.sub_add_cancel pos]
  · refine Or.inr ⟨j,fun i => ?_⟩
    rw [fixedChild (fun x hx => (sk x hx).2)]
    split <;> simp

omit [NeZero p] in
theorem GoodOne.deep (hp : 2 ≤ p) (g : GoodOne P s d)
    (same : ∀ x ∈ s, ∀ y ∈ s, prefixOf (P.seq x) d = prefixOf (P.seq y) d)
    (w : Word p) (ne : (node P s w).Nonempty) (le : d ≤ w.length) :
    GoodOne P (node P s w) w.length := by
  induction w with
  | nil =>
    have e : d=0 := by simpa using le
    subst d
    have h : node P s [] = s := filter_true_of_mem fun _ _ => rfl
    rw [h];exact g
  | cons i w ih =>
    by_cases len : d=w.length+1
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨hx,hw⟩ := mem_filter.mp hx
      have eq : node P s (i::w)=s := by
        apply filter_true_of_mem
        intro y hy
        have ht := same x hx y hy
        rw [len] at ht
        exact Eq.trans hw ht
      rw [eq,List.length_cons,← len];exact g
    · rw [node_cons] at ne ⊢
      have nw : (node P s w).Nonempty := ne.mono (filter_subset _ _)
      exact (ih nw (by simp at le;omega)).next hp i ne

def conditioned (hp : 2 ≤ p) (g : GoodOne P s d)
    (same : ∀ x ∈ s, ∀ y ∈ s, prefixOf (P.seq x) d = prefixOf (P.seq y) d) : Conditional p where
  count := fun w => (node P s w).card
  step := by
    intro w
    simp only [node_cons]
    by_cases ne : (node P s w).Nonempty
    · by_cases le : d ≤ w.length
      · exact (g.deep hp same w ne le).step hp
      · obtain ⟨x,hx⟩ := ne
        have fix : ∀ y ∈ node P s w, P.seq y w.length=P.seq x w.length :=
          fun y hy => prefix_agree (same _ (mem_filter.mp hy).1 _ (mem_filter.mp hx).1) (by omega)
        refine Or.inr ⟨P.seq x w.length,fun i => ?_⟩
        rw [fixedChild fix]
        split <;> simp
    · left
      intro i
      simp [not_nonempty_iff_eq_empty.mp ne,child]

end OrderFour.Selections
