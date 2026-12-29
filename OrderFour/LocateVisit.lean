import OrderFour.ReachedMarks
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

def Visit.input (z : Visit p q a b M A B e) :=
  family (colGate z.change.rows z.change.cols z.change.cg z.r z.s z.u z.v)

/-- A member of the event log can be reached from the source
at its two column halves. For a restoration the cut is on the far
side of the operation. -/
theorem Tape.locate (path : Tape M A B e π ρ H G S Z L)
    (z : Visit p q a b M A B e) (hz : z ∈ L) :
    ∃ U K, Tape M A B e π ρ H G S U K ∧ z.input ⊆ U := by
  induction path with
  | nil => simp at hz
  | @cons S U V Z R T K J one sub _ ih =>
    rcases List.mem_append.mp hz with here|later
    · have side : z.input=U ∨ z.input=V := by
        cases one with
        | cut h => rw [List.mem_singleton.mp here];exact Or.inl rfl
        | restore h => rw [List.mem_singleton.mp here];exact Or.inr rfl
        | _ => simp at here
      rcases side with left|right
      · exact ⟨S,[],.nil _,left ▸ sub⟩
      exact ⟨_,_,one.tape sub,right ▸ subset_union_left⟩
    obtain ⟨W,F,p,h⟩ := ih later
    exact ⟨W,K++F,.cons one sub p,h⟩

variable {d : Visit p q a b M A B e}
include env in
theorem Tape.at_visit (t : Tape M A B e π ρ H G (origin p q a b A B) Z L) (m : d ∈ L) :
    ∃ rest, Program M A B e (digitsOf π) (digitsOf ρ) (source A B a b)
      (onCols d.change.rows d.change.cols d.change.cg (before H d.r) (before G d.s)
        (d.change.cols.card.factorization p) (d.change.cols.card.factorization q)+rest) := by
  obtain ⟨U,K,pre,inc⟩ := t.locate d m
  have active := pre.arrival env
  rw [paint_split inc,Visit.input,d.place.paint_cols env] at active
  exact ⟨_,active⟩

end OrderFour.Process
