import Mathlib.Logic.Nontrivial.Basic
import Mathlib.Tactic.ByContra

/- The two-root step of Lemma 3.1. The one-tree observations supply
root functions of the opposite targets, constancy on a skip, and
the freedom to change a skipped target while keeping the output. -/
set_option autoImplicit false
namespace OrderFour.Roots
variable {A B R S : Type*}

/-- a and b are complete target assignments. Left and right give
their root targets. X and Y give the first digits of the output. -/
structure Rules (left : A → R) (right : B → S) (X : A → B → R) (Y : A → B → S)
    (F : B → Bool) (G : A → Bool) : Prop where
  useL : ∀ a b, F b = true → X a b = left a
  useR : ∀ a b, G a = true → Y a b = right b
  fixedL : ∀ a a' b, F b = false → X a b = X a' b
  fixedR : ∀ a b b', G a = false → Y a b = Y a b'
  changeL : ∀ a b, F b = false → ∀ i, ∃ c, left c = i ∧ G c = G a
  changeR : ∀ a b, G a = false → ∀ j, ∃ c, right c = j ∧ F c = F b
  cross : ∀ a b, F b = false → G a = false →
    ∀ u v, X u v = X a b ∨ Y u v = Y a b

def Varies (X : A → B → R) : Prop := ∃ a b c d, X a b ≠ X c d

variable {left : A → R} {right : B → S} {X : A → B → R} {Y : A → B → S}
variable {F : B → Bool} {G : A → Bool}
variable (h : Rules left right X Y F G)

include h

/-- Two outputs skipping both roots must be at the same centre. -/
theorem Rules.center (vx : Varies X) (vy : Varies Y) {a b c d}
    (hb : F b = false) (ha : G a = false) (hd : F d = false) (hc : G c = false) :
    X a b = X c d ∧ Y a b = Y c d := by
  rcases h.cross c d hd hc a b with e|e
  · refine ⟨e,?_⟩
    by_contra ne
    have fixed (u : A) (v : B) : X u v = X a b := by
      by_contra bad
      have h1 := (h.cross a b hb ha u v).resolve_left bad
      have h2 := (h.cross c d hd hc u v).resolve_left (fun t => bad (t.trans e.symm))
      exact ne (h1.symm.trans h2)
    obtain ⟨u,v,w,z,t⟩ := vx
    exact t ((fixed u v).trans (fixed w z).symm)
  · refine ⟨?_,e⟩
    by_contra ne
    have fixed (u : A) (v : B) : Y u v = Y a b := by
      by_contra bad
      have h1 := (h.cross a b hb ha u v).resolve_right bad
      have h2 := (h.cross c d hd hc u v).resolve_right (fun t => bad (t.trans e.symm))
      exact ne (h1.symm.trans h2)
    obtain ⟨u,v,w,z,t⟩ := vy
    exact t ((fixed u v).trans (fixed w z).symm)

theorem Rules.choose [Nontrivial R] [Nontrivial S] (vx : Varies X) (vy : Varies Y) :
    (∀ b, F b = true) ∨ ∀ a, G a = true := by
  by_cases skipL : ∃ b, F b = false
  · obtain ⟨b,hb⟩ := skipL
    right
    intro a
    cases ha : G a with
    | true => rfl
    | false =>
      have ex : ∃ d, F d = true := by
        by_contra bad
        have fixed (u v) : X u v = X a b := by
          have hv : F v = false := by
            cases hfv : F v with
            | false => rfl
            | true => exact (bad ⟨v,hfv⟩).elim
          exact (h.fixedL u a v hv).trans (h.center vx vy hv ha hb ha).1
        obtain ⟨u,v,w,z,t⟩ := vx
        exact t ((fixed u v).trans (fixed w z).symm)
      have ey : ∃ c, G c = true := by
        by_contra bad
        have fixed (u v) : Y u v = Y a b := by
          have hu : G u = false := by
            cases hgu : G u with
            | false => rfl
            | true => exact (bad ⟨u,hgu⟩).elim
          exact (h.fixedR u v b hu).trans (h.center vx vy hb hu hb ha).2
        obtain ⟨u,v,w,z,t⟩ := vy
        exact t ((fixed u v).trans (fixed w z).symm)
      obtain ⟨d,hd⟩ := ex
      obtain ⟨c,hc⟩ := ey
      obtain ⟨i,hi⟩ := exists_ne (X a b)
      obtain ⟨j,hj⟩ := exists_ne (Y a b)
      obtain ⟨u,hu,gu⟩ := h.changeL c b hb i
      obtain ⟨v,hv,fv⟩ := h.changeR a d ha j
      exfalso
      rcases h.cross a b hb ha u v with t|t
      · exact hi (hu.symm.trans ((h.useL u v (fv.trans hd)).symm.trans t))
      · exact hj (hv.symm.trans ((h.useR u v (gu.trans hc)).symm.trans t))
  · left
    intro b
    cases hb : F b with
    | false => exact (skipL ⟨b,hb⟩).elim
    | true => rfl

end OrderFour.Roots
