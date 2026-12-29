import OrderFour.Continue
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {a : Trace p} {b : Trace q}
variable [DecidableEq X] {g f : X → Bool}

def CompleteCut (P : Plan X p) (Q : Plan X q) (u v : ℕ) (f : X → Bool)
    (s : Finset X) : Prop :=
  ∃ ans : X → Trace p × Trace q, ∀ x ∈ s,
    let i := (ans x).1
    let j := (ans x).2
    Reach P.seq Q.seq u v 2 i j ∧ Finished P Q i j f ∧
    x ∈ current P Q i j ∧ current P Q i j ⊆ s ∧
    ∀ y ∈ current P Q i j, ans y=ans x

omit [NeZero p] [NeZero q] in
theorem combineCuts {I : Type*} [DecidableEq I] (key : X → I)
    (parts : ∀ i, CompleteCut P Q u v f (s.filter fun x => key x=i)) :
    CompleteCut P Q u v f s := by
  choose pick ok using parts
  refine ⟨fun x => pick (key x) x,fun x hx => ?_⟩
  obtain ⟨r,h,m,le,same⟩ := ok (key x) x (mem_filter.mpr ⟨hx,rfl⟩)
  refine ⟨r,h,m,le.trans (filter_subset _ _),fun y hy => ?_⟩
  have eq := (mem_filter.mp (le hy)).2
  change pick (key y) y = pick (key x) x
  rw [eq]
  exact same y hy

omit [NeZero p] [NeZero q] in
theorem emptyCut (P : Plan X p) (Q : Plan X q) (u v : ℕ) (f : X → Bool) :
    CompleteCut P Q u v f ∅ := ⟨fun _ => ([],[]),fun _ hx => (notMem_empty _ hx).elim⟩

theorem extend_both
    (hp : 3≤p) (hq : 3≤q) (cop : Nat.Coprime p q)
    {L R : ℕ} (pl : Bounded P L) (qr : Bounded Q R)
    (n : ℕ) (seed : Seed P Q u v a b g f)
    (len : L+R ≤ n+a.length+b.length) (al : a.length≤L) (br : b.length≤R) :
    CompleteCut P Q u v f (current P Q a b) := by
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    rcases seed.options hp hq pl qr with done|⟨l,st⟩|⟨l,st⟩
    · exact ⟨fun _ => (a,b),fun _ hx =>
        ⟨seed.past,done,hx,Subset.rfl,fun _ _ => rfl⟩⟩
    · obtain ⟨t,next⟩ := seed.move (by omega) (by omega) cop st
      apply combineCuts (fun x => P.seq x a.length)
      intro i
      change CompleteCut _ _ _ _ _ (child P _ _ _)
      rw [← current_next P Q a b i t]
      by_cases occ : (current P Q ((i,t)::a) b).Nonempty
      · obtain ⟨x,hx⟩ := occ
        rw [current_next] at hx
        obtain ⟨mem,eq⟩ := mem_filter.mp hx
        subst i
        exact ih (n-1) (by omega) (next x mem) (by simp;omega) l br
      · rw [not_nonempty_iff_eq_empty.mp occ];exact emptyCut _ _ _ _ _
    · rw [← swap_current P Q] at st
      obtain ⟨t,next⟩ := seed.swap.move (by omega) (by omega) cop.symm st
      rw [← swap_current P Q]
      apply combineCuts (fun x => Q.seq x b.length)
      intro i
      change CompleteCut _ _ _ _ _ (child Q _ _ _)
      rw [← current_next Q P b a i t]
      by_cases occ : (current Q P ((i,t)::b) a).Nonempty
      · obtain ⟨x,hx⟩ := occ
        rw [current_next] at hx
        obtain ⟨mem,eq⟩ := mem_filter.mp hx
        subst i
        rw [swap_current P Q]
        exact ih (n-1) (by omega) (next x mem).swap (by simp;omega) al l
      · rw [not_nonempty_iff_eq_empty.mp occ];exact emptyCut _ _ _ _ _

theorem finish_high (hp : 3 ≤ p) (hq : 3 ≤ q) (cop : Nat.Coprime p q)
    (seed : Seed P Q u v a b g f) :
    CompleteCut P Q u v f (current P Q a b) := by
  have cap {m : ℕ} (t : Plan X m) (n : ℕ) : ∃ k, n ≤ k ∧ Bounded t k := by
    let U := univ.biUnion t.marks
    refine ⟨n + U.sup id + 1,by omega,fun x i hi => ?_⟩
    have le : i ≤ U.sup id := le_sup (f:=id) (mem_biUnion.mpr ⟨x,mem_univ _,hi⟩)
    omega
  obtain ⟨L,al,pl⟩ := cap P a.length
  obtain ⟨R,br,qr⟩ := cap Q b.length
  exact extend_both hp hq cop pl qr (L+R) seed (by omega) al br

end OrderFour.Selections
