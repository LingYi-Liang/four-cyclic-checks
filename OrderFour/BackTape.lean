import OrderFour.Tape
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

omit [NeZero p] [NeZero q] in
theorem Bypass.reverse_signal {j k : Place N} (byP : Bypass p q a b A B e j k)
    (off : Signal H j.row.l false j.row.pts j.col.pts) :
    Signal (backward H) k.col.l false k.col.pts k.row.pts := by
  rw [← byP.rows,← byP.cols]
  have := byP.dest.left
  have := byP.one
  exact off.reverse (by omega)

include env

theorem Signed.turn (st : Signed M A B e π ρ H G R T U V L) :
    Signed M B A e π ρ (backward H) (backward G) T R (mirror V) (mirror U)
      (L.reverse.map (Visit.turn env)) := by
  cases st with
  | skipL h off =>
    rw [mirror,mirror,map_singleton,map_singleton,h.cols,h.rows]
    exact .skipL (h.reverse env) (h.reverse_signal off)
  | skipR h off =>
    rw [mirror,mirror,map_singleton,map_singleton,h.cols,h.rows]
    exact .skipR (h.reverse env.swap) (h.reverse_signal off)
  | @left _ _ _ _ j s v h on =>
    rw [(reverse_strip _ _ _ _ _ _ _ _).1,(reverse_strip _ _ _ _ _ _ _ _).2]
    apply Signed.left (h.back env)
    rw [Fin.rev_rev]
    exact on.reverse (by rw [Fin.val_rev];omega)
  | @right _ _ _ _ k s v h on =>
    rw [exchange_mirror,exchange_mirror,(reverse_strip _ _ _ _ _ _ _ _).1,
      (reverse_strip _ _ _ _ _ _ _ _).2]
    apply Signed.right (h.back env.swap)
    rw [Fin.rev_rev]
    exact on.reverse (by rw [Fin.val_rev];omega)
  | cut h => rw [mirror,mirror,family_exchange,family_exchange];exact .cut (h.flip env)
  | restore h => rw [mirror,mirror,family_exchange,family_exchange];exact .restore (h.flip env)

theorem Tape.turn (start : Stage p q a b A B e S) (path : Tape M A B e π ρ H G S Z L) :
    Tape M B A e π ρ (backward H) (backward G) (mirror Z) (mirror S)
      (L.reverse.map (Visit.turn env)) := by
  induction path with
  | nil => exact .nil _
  | @cons S U V Z R T L K one sub _ ih =>
    obtain ⟨next,clear⟩ := one.action.apply_to env start sub
    have inc : mirror V ⊆ mirror (V ∪ (S \ U)) := map_subset_map.mpr subset_union_left
    have last := (one.turn env).tape inc
    rw [inverse_update clear sub] at last
    rw [List.reverse_append,List.map_append]
    exact (ih next).append last

end OrderFour.Process
