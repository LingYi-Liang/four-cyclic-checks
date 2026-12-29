import OrderFour.Obstruction
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {a : Trace p} {b : Trace q}
variable {g f : X → Bool}

/-- Data at a high split before a possible continuation. -/
structure Seed (P : Plan X p) (Q : Plan X q) (u v : ℕ) (a : Trace p) (b : Trace q)
    (g f : X → Bool) : Prop where
  past : Reach P.seq Q.seq u v 2 a b
  two : Two P Q u v a b g
  agree : AtPair P Q u v a b g f

def Proceed (P : Plan X p) (s : Finset X) (d : ℕ) :=
  Active P s d ∨ Constant P s d

omit [NeZero p] [NeZero q] in
theorem swap_current (P : Plan X p) (Q : Plan X q) (a : Trace p) (b : Trace q) :
    current Q P b a = current P Q a b := bucket_swap _ _ _ _

omit [NeZero p] [NeZero q] in
theorem Seed.swap (seed : Seed P Q u v a b g f) : Seed Q P v u b a g f := by
  refine ⟨seed.past.swap,seed.two.swap,?_⟩
  rw [AtPair,swap_current P Q]
  exact (show Mutual _ _ _ _ _ _ _ _ _ from seed.agree).swap

omit [NeZero p] [NeZero q] in
theorem Seed.lift (seed : Seed P Q u v a b g f) {i t}
    (reach : Reach P.seq Q.seq u v 2 ((i,t)::a) b)
    (localStep : Two P Q u v ((i,t)::a) b g) :
    Seed P Q u v ((i,t)::a) b g f := by
  have old := seed.agree
  unfold AtPair at old
  refine ⟨reach,localStep,localStep.valid,?_,?_,?_⟩
  · rw [current_next]
    intro x hx y hy
    obtain ⟨hx,vx⟩ := mem_filter.mp hx
    obtain ⟨hy,vy⟩ := mem_filter.mp hy
    rw [List.length_cons,prefixOf,prefixOf,vx,vy,old.beforeL _ hx _ hy]
  · rw [current_next]
    exact fun x hx y hy => old.beforeR x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  · rw [current_next]
    intro x hx y hy ne p0 q0
    obtain ⟨hx,vx⟩ := mem_filter.mp hx
    obtain ⟨hy,vy⟩ := mem_filter.mp hy
    obtain ⟨bit,l,r⟩ := old.pair _ hx _ hy ne
      (fun c => p0 (Plan.clash_later c (vx.trans vy.symm))) q0
    exact ⟨bit,fun j le => l j (by simp at le;omega),r⟩

theorem Seed.move (seed : Seed P Q u v a b g f) (hp : 2≤p) (hq : 2≤q)
    (cp : Nat.Coprime p q) (step : Proceed P (current P Q a b) a.length) :
    ∃ t : Bool, ∀ x ∈ current P Q a b, Seed P Q u v ((P.seq x a.length,t)::a) b g f := by
  rcases step with sel|⟨i,fix⟩
  · have all := fun j => seed.two.split sel j
    exact ⟨true,fun x _ => seed.lift
      (.lb seed.past (fun j => (all j).local_data hp hq cp) _) (all _)⟩
  · have next := seed.two.skip hp fix
    refine ⟨false,fun x hx => ?_⟩
    rw [fix x hx]
    exact seed.lift (.ls seed.past fix (next.local_data hp hq cp)) next

omit [Fintype X] [NeZero p] [NeZero q] in
theorem bounded_mono {n} (h : Bounded P n) (le : n ≤ d) : Bounded P d :=
  fun x i hi => lt_of_lt_of_le (h x i hi) le

theorem Seed.options [DecidableEq X] (seed : Seed P Q u v a b g f)
    (hp : 3 ≤ p) (hq : 3 ≤ q)
    {L R : ℕ} (pl : Bounded P L) (qr : Bounded Q R) :
    Finished P Q a b f ∨
    (a.length<L ∧ Proceed P (current P Q a b) a.length) ∨
    (b.length<R ∧ Proceed Q (current P Q a b) b.length) := by
  let s := current P Q a b
  have m := seed.agree
  unfold AtPair at m
  by_cases vf : Different s f
  · by_cases lt : a.length<L
    · by_cases rt : b.length<R
      · by_cases x : Proceed P s a.length
        · exact Or.inr (Or.inl ⟨lt,x⟩)
        by_cases y : Proceed Q s b.length
        · exact Or.inr (Or.inr ⟨rt,y⟩)
        exact Or.inl (stop hp hq seed.two seed.agree (fun h => x (.inl h))
          (fun h => y (.inl h)) (fun h => x (.inr h)) (fun h => y (.inr h)))
      · refine Or.inr (Or.inl ⟨lt,or_iff_not_imp_left.mpr fun na => ?_⟩)
        exact m.common_or_fixed (by omega)
          (Free.exhausted _ _ _ (bounded_mono qr (by omega))) vf na
    · have pfree := Free.exhausted P s g (bounded_mono pl (le_of_not_gt lt))
      by_cases rt : b.length<R
      · refine Or.inr (Or.inr ⟨rt,or_iff_not_imp_left.mpr fun na => ?_⟩)
        exact m.swap.common_or_fixed (by omega) pfree vf na
      · have qfree := Free.exhausted Q s g (bounded_mono qr (le_of_not_gt rt))
        have pair (x) (hx : x ∈ s) (y) (hy : y ∈ s) (ne : g x ≠ g y) :
            f x=f y := (m.pair _ hx _ hy ne (pfree _ hx _ hy ne) (qfree _ hx _ hy ne)).1
        left;left
        intro x hx y hy
        by_cases e : g x=g y
        · obtain ⟨z,hz,hg⟩ := m.occupied (!(g y))
          exact (pair _ hx _ hz (by rw [hg,e];simp)).trans
            (pair _ hy _ hz (by rw [hg];simp)).symm
        exact pair x hx y hy e
  · left;left
    exact fun x hx y hy => Classical.byContradiction fun ne => vf ⟨x,hx,y,hy,ne⟩

end OrderFour.Selections
