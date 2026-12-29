import OrderFour.SkipActions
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

def exchange (S : Finset (Place N)) := S.map (across N).toEmbedding
def mirror (S : Finset (Place N)) := S.map (up N).toEmbedding

/-- A reversible replacement inside a rectangle. The other axis
is obtained by exchanging the two depth labels on each wing. -/
inductive Action (M : ℕ) (A B : Finset (ZMod N)) (e : Bool)
    (π : ZMod N →+* ZMod (p^a)) (ρ : ZMod N →+* ZMod (q^b)) :
    Finset (ZMod N) → Finset (ZMod N) → Finset (Place N) → Finset (Place N) → Prop
  | skipL {x y : Place N} (h : Bypass p q a b A B e x y) :
      Action M A B e π ρ x.row.pts x.col.pts {x} {y}
  | skipR {x y : Place N} (h : Bypass q p b a A B e x y) :
      Action M A B e π ρ x.row.pts x.col.pts {x.swap} {y.swap}
  | left {D W R T : Finset (ZMod N)} {j : Fin a} {s v : ℕ} (h : StripMove q b M A B D W R T e π j s v) :
      Action M A B e π ρ R T (family (colStrip D W R T π j s v))
        (family (rowStrip D W R T π j s v))
  | right {D W R T : Finset (ZMod N)} {k : Fin b} {s v : ℕ} (h : StripMove p a M A B D W R T e ρ k s v) :
      Action M A B e π ρ R T (exchange (family (colStrip D W R T ρ k s v)))
        (exchange (family (rowStrip D W R T ρ k s v)))
  | cut {D W : Finset (ZMod N)} {f g : ZMod N → Bool} {r s u v : ℕ} (h : Gate p q a b M A B D W e f g r s u v) :
      Action M A B e π ρ D W (family (colGate D W g r s u v))
        (family (rowGate D W f r s u v))
  | restore {D W : Finset (ZMod N)} {f g : ZMod N → Bool} {r s u v : ℕ} (h : Gate p q a b M A B D W e f g r s u v) :
      Action M A B e π ρ D W (family (rowGate D W f r s u v))
        (family (colGate D W g r s u v))

variable (env : Setting p q a b M A B)
variable (step : Action M A B e π ρ R T U V)
include env step

theorem Action.sections :
    SectionAt p q a b A B e R T U ∧ SectionAt p q a b A B e R T V := by
  cases step with
  | skipL k => exact ⟨k.before,k.after⟩
  | skipR k =>
    have m := k.before.exchange
    have n := k.after.exchange
    rw [map_singleton] at m n
    exact ⟨m,n⟩
  | left l => exact ⟨l.before env,l.after env⟩
  | right l => exact ⟨(l.before env.swap).exchange,(l.after env.swap).exchange⟩
  | cut h => exact ⟨h.cols,h.rows⟩
  | restore h => exact ⟨h.rows,h.cols⟩

theorem Action.apply_to (old : Stage p q a b A B e S) (sub : U ⊆ S) :
    Stage p q a b A B e (V ∪ (S \ U)) ∧ Disjoint V (S \ U) := by
  obtain ⟨before,after⟩ := step.sections env
  exact ⟨old.replace before after sub,old.clear before after sub⟩

omit env step

/-- A finite chronological sequence of actual replacements.
No final markings or binary visits are specified in this type. -/
inductive Journey (M : ℕ) (A B : Finset (ZMod N)) (e : Bool)
    (π : ZMod N →+* ZMod (p^a)) (ρ : ZMod N →+* ZMod (q^b))
    (S : Finset (Place N)) : Finset (Place N) → Prop
  | start : Journey M A B e π ρ S S
  | more {Z U V : Finset (Place N)} {R T : Finset (ZMod N)} (past : Journey M A B e π ρ S Z)
      (step : Action M A B e π ρ R T U V) (sub : U ⊆ Z) :
      Journey M A B e π ρ S (V ∪ (Z \ U))

theorem Journey.trans (f : Journey M A B e π ρ S U) (g : Journey M A B e π ρ U Z) :
    Journey M A B e π ρ S Z := by
  induction g with
  | start => exact f
  | more _ step sub ih => exact .more ih step sub

include env in
theorem Journey.valid (h : Stage p q a b A B e S) (f : Journey M A B e π ρ S U) :
    Stage p q a b A B e U := by
  induction f with
  | start => exact h
  | more _ step sub ih => exact (step.apply_to env ih sub).1

end OrderFour.Process
