import OrderFour.SameType
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {a : Trace p} {b : Trace q}
variable {L L' : X → Finset (Fin d)} {R R' : X → Finset (Fin e)}
variable {α : X → Atoms.Stream p} {β : X → Atoms.Stream q}
variable {pol g g' : X → Bool}

def mix {d : ℕ} (pol : X → Bool) (L L' : X → Finset (Fin d)) (x : X) :=
  if pol x then L x else L' x

omit [NeZero p] [Fintype X] in
theorem pass_of_marks {x : X} {t} (e : L x=L' x)
    (h : (finite α L).pass 0 x t) : (finite α L').pass 0 x t := by
  simpa only [Plan.pass,Plan.tail,finite,e] using h

omit [NeZero p] [NeZero q] [Fintype X] in
theorem separate_of_targets
    (n : ∀ a b, ∀ x ∈ s, ∀ y ∈ s, P.pass 0 x a → Q.pass 0 x b →
        P.pass 0 y a → Q.pass 0 y b → x=y) {x y} (hx : x ∈ s) (hy : y ∈ s) (ne : x≠y) :
    P.clash 0 x y ∨ Q.clash 0 x y := by
  by_contra! bad
  obtain ⟨a,l,r⟩ := Plan.common bad.1
  obtain ⟨b,l',r'⟩ := Plan.common bad.2
  exact ne (n a b _ hx _ hy l l' r r')

theorem mixed_valid (hp : 3≤p) (hq : 4<q) (cp : Nat.Coprime p q)
    (h : Initial (finite α L) (finite β R) u v pol g)
    (k : Initial (finite α L') (finite β R') u v pol g')
    (same : ∀ x, pol x=false → g x=g' x) (i : Bool) :
    Valid (finite α (mix pol L L')) (finite β (mix pol R R')) (side univ g i) 0 0 u v := by
  have aux (x) (hx : x ∈ side univ g i) (e : pol x=false) : x ∈ side univ g' i :=
    mem_filter.mpr ⟨mem_univ _,(same x e).symm.trans (mem_filter.mp hx).2⟩
  refine ⟨?_,?_,(h.valid i).size,?_⟩
  · intro x hx
    rw [finite_count]
    cases e : pol x
    · rw [mix,if_neg (by simp [e]),← finite_count α L' x]
      exact (k.valid _).left _ (aux _ hx e)
    · rw [mix,if_pos e,← finite_count α L x];exact (h.valid _).left _ hx
  · intro x hx
    rw [finite_count]
    cases e : pol x
    · rw [mix,if_neg (by simp [e]),← finite_count β R' x]
      exact (k.valid _).right _ (aux _ hx e)
    · rw [mix,if_pos e,← finite_count β R x];exact (h.valid _).right _ hx
  · intro x hx y hy ne
    refine separate_of_targets ?_ hx hy ne
    intro a b s hs t ht l r m n
    cases es : pol s <;> cases et : pol t
    · exact (k.valid i).unique a b
        ⟨aux _ hs es,pass_of_marks (by simp [mix,es]) l,pass_of_marks (by simp [mix,es]) r⟩
        ⟨aux _ ht et,pass_of_marks (by simp [mix,et]) m,pass_of_marks (by simp [mix,et]) n⟩
    · have e := meet_signs hp hq cp k h rfl rfl (r:=a) (s:=b) (x:=s) (y:=t)
        (pass_of_marks (by simp [mix,es]) l) (pass_of_marks (by simp [mix,es]) r)
        (pass_of_marks (by simp [mix,et]) m) (pass_of_marks (by simp [mix,et]) n)
      simp [es,et] at e
    · have e := meet_signs hp hq cp h k rfl rfl (r:=a) (s:=b) (x:=s) (y:=t)
        (pass_of_marks (by simp [mix,es]) l) (pass_of_marks (by simp [mix,es]) r)
        (pass_of_marks (by simp [mix,et]) m) (pass_of_marks (by simp [mix,et]) n)
      simp [es,et] at e
    · exact (h.valid i).unique a b
        ⟨hs,pass_of_marks (by simp [mix,es]) l,pass_of_marks (by simp [mix,es]) r⟩
        ⟨ht,pass_of_marks (by simp [mix,et]) m,pass_of_marks (by simp [mix,et]) n⟩

omit [NeZero p] [NeZero q] [Fintype X] in
theorem on_subset (h : Valid (finite α L) (finite β R) s 0 0 u v) :
    Valid (finite (fun x : ↥s => α x.val) (fun x => L x.val))
      (finite (fun x => β x.val) (fun x => R x.val)) univ 0 0 u v := by
  refine ⟨fun x _ => h.left _ x.property,fun x _ => h.right _ x.property,
    by rw [card_univ,Fintype.card_coe,h.size],fun x _ y _ ne => ?_⟩
  exact h.separated _ x.property _ y.property (fun he => ne (Subtype.ext he))

/-- Lemma 6.2 on the part for which the initial binary half agrees
between the two runs. The transpose supplies the other part. -/
theorem same_on_low (hp : 3≤p) (hq : 4<q) (cp : Nat.Coprime p q)
    (h : Initial (finite α L) (finite β R) u v pol g)
    (k : Initial (finite α L') (finite β R') u v pol g')
    (same : ∀ x, pol x=false → g x=g' x) (x : X) (hx : pol x=false) :
    L x=L' x ∧ R x=R' x := by
  have m := mixed_valid hp hq cp h k same (g x)
  let y : ↥(side univ g (g x)) := ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨e,f⟩ := (Selections.compare (by omega) hq cp (on_subset (h.valid (g x)))
    (on_subset m) y).same
  change L x = mix pol L L' x at e
  change R x = mix pol R R' x at f
  simpa only [mix,hx,Bool.false_eq_true,if_false] using And.intro e f

end OrderFour.Selections
