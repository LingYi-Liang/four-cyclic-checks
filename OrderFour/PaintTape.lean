import OrderFour.GateLabels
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

include env

theorem Gate.frozen (gate : Gate p q a b M A B D W e f g r s u v) :
    Frozen (digitsOf π) D W (before H r) ∧ Frozen (digitsOf ρ) D W (before G s) :=
  ⟨gate.row.frozen env.divleft (Nat.le.intro gate.left) Subset.rfl H π W,
    gate.row.exchange.frozen env.swap.divleft (Nat.le.intro gate.right) Subset.rfl G ρ W⟩

theorem Signed.program (st : Signed M A B e π ρ H G R T U V L) (sizes : Sizes p q U) :
    Program M A B e (digitsOf π) (digitsOf ρ) (paint p q H G U) (paint p q H G V) := by
  cases st with
  | skipL h off => exact h.encode off
  | skipR h off => exact h.encode_right off
  | left h on => exact h.encode env on
  | right h on => exact h.encode_right env.swap on
  | cut gate =>
    rw [gate.paint_cols env,gate.paint_rows]
    obtain ⟨a,b⟩ := gate.frozen (H:=H) (G:=G) (π:=π) (ρ:=ρ) env
    exact .binary gate.step a b
  | restore gate =>
    rw [gate.paint_cols env,gate.paint_rows]
    obtain ⟨a,b⟩ := gate.frozen (H:=H) (G:=G) (π:=π) (ρ:=ρ) env
    exact .undo gate.step a b (gate.recorded_width env sizes)

theorem Tape.program (t : Tape M A B e π ρ H G S Z L)
    (stage : Stage p q a b A B e S) (sizes : Sizes p q S) :
    Program M A B e (digitsOf π) (digitsOf ρ) (paint p q H G S) (paint p q H G Z) := by
  induction t with
  | nil => exact .id _
  | @cons S U V Z R T L K act sub _ ih =>
    obtain ⟨next,dis⟩ := act.action.apply_to env stage sub
    have widths := (Journey.more Journey.start act.action sub).sizes env sizes
    refine Program.trans ?_ (ih next widths)
    rw [paint_split sub,paint_join dis]
    exact (act.program env (fun _ h => sizes _ (sub h))).disjoint _

theorem Tape.arrival (t : Tape M A B e π ρ H G (origin p q a b A B) Z L) :
    Program M A B e (digitsOf π) (digitsOf ρ) (source A B a b) (paint p q H G Z) := by
  have law := t.program env (env.start _) (origin_sizes _ _ _ _ _ _)
  rw [paint_start] at law
  exact law

end OrderFour.Process
