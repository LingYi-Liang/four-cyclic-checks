import OrderFour.Readout
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs

/- The dependency argument at a nonconstant stop in Lemma 7.2.
A target tree consists of its root letter and a separate assignment
in each of the subtrees. -/
set_option autoImplicit false
namespace OrderFour.Halves
variable {D T B L : Type*}

/-- A function determined by either of two independent coordinates
cannot depend on those coordinates. Here b denotes all shared targets. -/
theorem independent [DecidableEq D] [Nonempty T] {i j : D} (ne : i ≠ j)
    (u v : T → B → L) (agree : ∀ (x : D → T) b, u (x i) b = v (x j) b) :
    ∃ f : B → L, (∀ t b, u t b = f b) ∧ ∀ t b, v t b = f b := by
  have e (s t : T) (b : B) : u s b = v t b := by
    have h := agree (Function.update (fun _ => t) i s) b
    simpa only [Function.update_self,Function.update_of_ne ne.symm] using h
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  exact ⟨v t,fun s => e s t,fun s b => (e t s b).symm.trans (e t t b)⟩

/-- If the other selected root always agrees with the target, the
simultaneous-skip property forces the root in this half to be selected.
One skipped output could be kept while changing the target arbitrarily. -/
theorem align [Nontrivial D] (digit : D → B → D) (select : D → B → Bool)
    (matchRoot : ∀ d b, digit d b = d)
    (skip : ∀ d b, select d b = false → ∀ e, digit e b = digit d b) :
    ∀ d b, select d b = true := by
  intro d b
  cases he : select d b with
  | true => rfl
  | false =>
    obtain ⟨e,ne⟩ := exists_ne d
    exact (ne ((matchRoot e b).symm.trans ((skip d b he e).trans (matchRoot d b)))).elim

def Uses (f : D → (D → T) → L) (i : D) : Prop :=
  ∀ a b x y, x i = y i → f a x = f b y

def Branch (f : D → (D → T) → L) : Prop :=
  ∀ a x y, x a = y a → f a x = f a y

def Changes (f : D → (D → T) → L) : Prop :=
  ∃ a b x y, f a x ≠ f b y

variable [DecidableEq D] {f : D → (D → T) → L}

theorem uniqueRoot (nc : Changes f) {i j : D} (hi : Uses f i) (hj : Uses f j) : i = j := by
  by_contra ne
  obtain ⟨a,b,x,y,h⟩ := nc
  let z := Function.update y i (x i)
  apply h
  exact (hi a b x z (by simp [z])).trans
    (hj b b z y (by simp [z,Ne.symm ne]))

theorem noBranch [Nontrivial D] (nc : Changes f) {i : D} (hi : Uses f i)
    (active : Branch f) : False := by
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨a,b,x,y,h⟩ := nc
  let z := Function.update y i (x i)
  apply h
  exact (hi a j x z (by simp [z])).trans
    ((active j z y (by simp [z,ne])).trans (hi j b y y rfl))

/-- Contexts range over both halves and all assignments on the first
tree. A value of none denotes branching and some i denotes a fixed
root. Under the conditional one-tree alternatives, all contexts must
make the same choice whenever the output label varies. -/
theorem commonRoot [Nontrivial D] {C : Type*} (mode : C → Option D)
    (nc : Changes f)
    (branch : ∀ c, mode c = none → Branch f)
    (fixed : ∀ c i, mode c = some i → Uses f i) :
    (∀ c, mode c = none) ∨ ∃ i, ∀ c, mode c = some i := by
  by_cases he : ∃ c i, mode c = some i
  · obtain ⟨c,i,h⟩ := he
    have hi := fixed c i h
    refine Or.inr ⟨i,fun d => ?_⟩
    cases hd : mode d with
    | none => exact (noBranch nc hi (branch d hd)).elim
    | some j => exact congrArg some (uniqueRoot nc (fixed d j hd) hi)
  · left
    intro c
    cases hc : mode c with
    | none => rfl
    | some i => exact (he ⟨c,i,hc⟩).elim

end OrderFour.Halves
