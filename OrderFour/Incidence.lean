import OrderFour.VisitCuts
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {S U V Z : Finset (Place N)}
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {i : Fin p}
variable {ρ : ZMod N →+* ZMod (q^b)} {k : Fin b}
variable {f g : ZMod N → Bool}
variable (env : Setting p q a b M A B)
variable {H H' : Marks N a} {G G' : Marks N b}
variable {L K J : Log p q a b M A B e}

variable {n : ℕ} {sched : Fin n → Visit p q a b M A B e} {ids : List (Fin n)}
variable {z0 z1 : Place N}

def steps (f : Fin n → Visit p q a b M A B e) := fun i => (f i).change

def visits (f : Fin n → Visit p q a b M A B e) (l : List (Fin n)) (x y : ZMod N) :=
  l.filter fun i => decide ((f i).change.atCell x y)

omit [NeZero p] [NeZero q]

theorem visits_cons {i : Fin n} (h : (sched i).change.atCell x y) :
    visits sched (i::ids) x y=i::visits sched ids x y := by simp [visits,h]

theorem visits_skip {i : Fin n} (h : ¬(sched i).change.atCell x y) :
    visits sched (i::ids) x y=visits sched ids x y := by simp [visits,h]

theorem exposure {i : Fin n} (word : ∀ j, j ∈ ids) :
    i ∈ visits sched ids x y ↔ (steps sched i).atCell x y := by
  simp [visits,steps,word]

omit [NeZero N] in
theorem zero_ids {X : Type} (f : Fin n → X) (none : ids.map f=[]) : ids=[] :=
  List.map_eq_nil_iff.mp none

omit [NeZero N] in
theorem one_id {X : Type} (f : Fin n → X) {d : X} (one : ids.map f=[d]) :
    ∃ i, ids=[i] ∧ f i=d := by
  cases ids with
  | nil => simp at one
  | cons a l =>
    simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at one
    exact ⟨a,by rw [one.2],one.1⟩

abbrev Lag (a b : Place N) := Transit a.row.parent a.col.parent a.row.pts a.col.pts
  b.row.parent b.col.parent b.row.pts b.col.pts

def Visit.prior (k : Visit p q a b M A B e) (x y : ZMod N) : Place N :=
  ⟨⟨k.r,k.s,k.change.rows,k.change.rowBefore x⟩,⟨k.u,k.v,k.change.cols,k.change.colBefore y⟩⟩

def Visit.post (k : Visit p q a b M A B e) (x y : ZMod N) : Place N :=
  ⟨⟨k.r,k.s,k.change.rows,k.change.rowAfter x⟩,⟨k.u,k.v,k.change.cols,k.change.colAfter y⟩⟩

inductive Remainder (f : Fin n → Visit p q a b M A B e)
    (x y : ZMod N) (z : Place N) : List (Fin n) → Prop
  | finish (ok : ∃ k, Odd k ∧ B.card=k*z.col.pts.card) : Remainder f x y z []
  | visit (i : Fin n) (l : List (Fin n)) (leg : Lag z ((f i).prior x y))
      (path : Passage (steps f) x y (i::l)) : Remainder f x y z (i::l)

theorem Remainder.extend (r : Remainder sched x y z1 ids) (leg : Lag z0 z1) :
    Remainder sched x y z0 ids := by
  cases r with
  | finish finish =>
    obtain ⟨l,ol,m⟩ := finish
    obtain ⟨k,ok,eq⟩ := leg.size
    exact .finish ⟨l*k,ol.mul ok,by rw [m,eq,mul_assoc]⟩
  | visit i l before path => exact .visit i l (leg.trans before) path

theorem Remainder.add {i : Fin n}
    (r : Remainder sched x y ((sched i).post x y) ids) :
    Remainder sched x y ((sched i).prior x y) (i::ids) := by
  have rows : (sched i).change.rowBefore x ⊆ (sched i).change.rows := by
    rw [Change.rowBefore]
    split
    · exact Subset.rfl
    exact filter_subset _ _
  have cols : (sched i).change.colBefore y ⊆ (sched i).change.cols := by
    rw [Change.colBefore]
    split
    · exact filter_subset _ _
    exact Subset.rfl
  refine .visit i ids (.id rows cols) ?_
  cases r with
  | finish done => exact .done _ done
  | visit j l via path => exact .more i j l via path

end OrderFour.Process
