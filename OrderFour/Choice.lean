import OrderFour.Samples
import OrderFour.Roots
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}

def Ready (P : Plan X p) (s : Finset X) (d : ℕ) :=
  (∀ x ∈ s, d ∈ P.marks x) ∨ ∃ i, ∀ x ∈ s, d ∉ P.marks x ∧ P.seq x d = i

omit [NeZero p] in
theorem clash_if_skip {x y : X} (h : P.clash d x y) (skip : d ∉ P.marks x) :
    P.seq x d = P.seq y d := by
  obtain ⟨i,hi,_,eq,_⟩ := h
  obtain ⟨hm,le⟩ := mem_filter.mp hi
  have ne : d ≠ i := fun e => skip (e.symm ▸ hm)
  exact prefix_agree eq (lt_of_le_of_ne le ne)

theorem Valid.fixed (h : Valid P Q s d e u v) (hp : 2 ≤ p)
    {i} (fix : ∀ x ∈ s, P.seq x d=i) : Ready P s d := by
  right
  refine ⟨i,fun x hx => ⟨?_,fix x hx⟩⟩
  let b := fun w : Word q => Q.seq x w.length
  exact (h.exact.fixRight b).fixed hp (fun y hy => fix y (mem_filter.mp hy).1)
    x (mem_filter.mpr ⟨hx,Q.selfPass _ _⟩)

/-- At a common pair of prefixes at least one of the next digits
is fixed and skipped throughout, or selected throughout. -/
theorem Valid.ready (h : Valid P Q s d e u v) (hp : 2 ≤ p) (hq : 2 ≤ q)
    {l : Word p} {r : Word q} (lp : ∀ x ∈ s, prefixOf (P.seq x) d = l)
    (rp : ∀ x ∈ s, prefixOf (Q.seq x) e = r) :
    Ready P s d ∨ Ready Q s e := by
  have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
  choose out good using fun a b => (h.exact a b).exists
  have unique (a b x) (hx : x ∈ s) (pa : P.pass d x a) (pb : Q.pass e x b) :
      out a b=x := h.unique a b (good a b) ⟨hx,pa,pb⟩
  have reaches (x) (hx : x ∈ s) : ∃ a b, out a b=x :=
    ⟨_,_,unique _ _ x hx (P.selfPass x d) (Q.selfPass x e)⟩
  let U := fun a b => P.seq (out a b) d
  let V := fun a b => Q.seq (out a b) e
  let F := fun b => decide (∀ x ∈ keep Q s e b, d ∈ P.marks x)
  let G := fun a => decide (∀ x ∈ keep P s d a, e ∈ Q.marks x)
  have lmem (a b) : out a b ∈ keep Q s e b :=
    mem_filter.mpr ⟨(good a b).1,(good a b).2.2⟩
  have rmem (a b) : out a b ∈ keep P s d a :=
    mem_filter.mpr ⟨(good a b).1,(good a b).2.1⟩
  have lf (a b) : F b = true ↔ d ∈ P.marks (out a b) := by
    unfold F
    rw [decide_eq_true_eq]
    refine ⟨fun f => f _ (lmem a b),fun m => ?_⟩
    rcases (h.exact.fixRight b).dichotomy hp with act|⟨_,sk⟩
    · exact act
    · exact ((sk _ (lmem a b)).1 m).elim
  have rg (a b) : G a = true ↔ e ∈ Q.marks (out a b) := by
    unfold G
    rw [decide_eq_true_eq]
    refine ⟨fun f => f _ (rmem a b),fun m => ?_⟩
    rcases (h.swap.exact.fixRight a).dichotomy hq with act|⟨_,sk⟩
    · exact act
    · exact ((sk _ (rmem a b)).1 m).elim
  have ls (a b) (t : F b=false) : d ∉ P.marks (out a b) := by
    rw [← lf,t]; decide
  have rs (a b) (t : G a=false) : e ∉ Q.marks (out a b) := by
    rw [← rg,t]; decide
  have rules : Roots.Rules (fun a => a l) (fun b => b r) U V F G := by
    constructor
    · intro a b t
      have f := (good a b).2.1 d (mem_filter.mpr ⟨(lf a b).mp t,le_rfl⟩)
      rw [lp _ (good a b).1] at f
      exact f.symm
    · intro a b t
      have f := (good a b).2.2 e (mem_filter.mpr ⟨(rg a b).mp t,le_rfl⟩)
      rw [rp _ (good a b).1] at f
      exact f.symm
    · exact fun a a' b t => (h.exact.fixRight b).if_skip
        (lmem a b) (ls a b t) _ (lmem a' b)
    · exact fun a b b' t => (h.swap.exact.fixRight a).if_skip
        (rmem a b) (rs a b t) _ (rmem a b')
    · intro a b t i
      have len : l.length=d := by rw [← lp _ (good a b).1,prefix_length]
      have eq := unique (setAt a d i) b _ (good a b).1
        ((pass_set _ _).mpr ⟨fun w => ((ls a b t) w).elim,
          (pass_skip (ls a b t) a).mp (good a b).2.1⟩) (good a b).2.2
      refine ⟨setAt a d i,by simp [setAt,len],?_⟩
      exact Bool.eq_iff_iff.mpr (by rw [rg _ b,rg a b,eq])
    · intro a b t j
      have len : r.length=e := by rw [← rp _ (good a b).1,prefix_length]
      have eq := unique a (setAt b e j) _ (good a b).1 (good a b).2.1
        ((pass_set _ _).mpr ⟨fun w => ((rs a b t) w).elim,
          (pass_skip (rs a b t) b).mp (good a b).2.2⟩)
      refine ⟨setAt b e j,by simp [setAt,len],?_⟩
      exact Bool.eq_iff_iff.mpr (by rw [lf a _,lf a b,eq])
    · intro a b f g m n
      by_cases z : out a b = out m n
      · exact Or.inl (congrArg (fun x => P.seq x d) z.symm)
      rcases h.separated _ (good a b).1 _ (good m n).1 z with v|v
      · exact Or.inl (clash_if_skip v (ls a b f)).symm
      · exact Or.inr (clash_if_skip v (rs a b g)).symm
  by_cases vu : Roots.Varies U
  · by_cases vv : Roots.Varies V
    · rcases rules.choose vu vv with f|g
      · left;left
        intro x hx
        obtain ⟨a,b,rfl⟩ := reaches x hx
        exact (lf a b).mp (f b)
      · right;left
        intro x hx
        obtain ⟨a,b,rfl⟩ := reaches x hx
        exact (rg a b).mp (g a)
    · right
      apply h.swap.fixed hq (i:=V (fun _ => 0) (fun _ => 0))
      intro x hx
      obtain ⟨a,b,rfl⟩ := reaches x hx
      exact Classical.byContradiction fun he => vv ⟨a,b,(fun _ => 0),(fun _ => 0),he⟩
  · left
    apply h.fixed hp (i:=U (fun _ => 0) (fun _ => 0))
    intro x hx
    obtain ⟨a,b,rfl⟩ := reaches x hx
    exact Classical.byContradiction fun he => vu ⟨a,b,(fun _ => 0),(fun _ => 0),he⟩

end OrderFour.Selections
