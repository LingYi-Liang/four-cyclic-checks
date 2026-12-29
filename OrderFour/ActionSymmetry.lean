import OrderFour.Actions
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

omit [NeZero q] [NeZero p] [NeZero N] in
theorem exchange_twice (S : Finset (Place N)) : exchange (exchange S)=S := by
  rw [exchange,exchange,map_map]
  exact map_refl

omit [NeZero q] [NeZero p] [NeZero N] in
theorem mirror_twice (S : Finset (Place N)) : mirror (mirror S)=S := by
  rw [mirror,mirror,map_map]
  exact map_refl

omit [NeZero q] [NeZero p] [NeZero N] in
theorem exchange_mirror (S : Finset (Place N)) : mirror (exchange S)=exchange (mirror S) := by
  rw [mirror,exchange,map_map,exchange,mirror,map_map]
  rfl

variable (env : Setting p q a b M A B)
variable (step : Action M A B e π ρ R T U V)

include step in
theorem Action.swap :
    Action M A B e ρ π R T (exchange U) (exchange V) := by
  cases step with
  | skipL k => rw [exchange,exchange,map_singleton,map_singleton];exact .skipR k
  | skipR k => rw [exchange,exchange,map_singleton,map_singleton];exact .skipL k
  | left l => exact .right l
  | right l => rw [exchange_twice,exchange_twice];exact .left l
  | cut h => rw [exchange,exchange,family_exchange,family_exchange];exact .cut h.exchange
  | restore h => rw [exchange,exchange,family_exchange,family_exchange];exact .restore h.exchange

omit [NeZero q] [NeZero N] in
theorem reverse_strip (D W R T : Finset (ZMod N))
    (π : ZMod N →+* ZMod (p^a)) (j : Fin a) (s v : ℕ) :
    mirror (family (rowStrip D W R T π j s v))=family (colStrip W D T R π j.rev v s) ∧
    mirror (family (colStrip D W R T π j s v))=family (rowStrip W D T R π j.rev v s) := by
  simp only [mirror,family_exchange,colStrip,rowStrip,horizontalFamily,verticalFamily,Fin.rev_rev]
  exact ⟨rfl,rfl⟩

include env step in
theorem Action.reverse :
    Action M B A e π ρ T R (mirror V) (mirror U) := by
  cases step with
  | skipL k =>
    rw [mirror,mirror,map_singleton,map_singleton,k.rows,k.cols]
    exact .skipL (k.reverse env)
  | skipR k =>
    rw [mirror,mirror,map_singleton,map_singleton,k.rows,k.cols]
    exact .skipR (k.reverse env.swap)
  | left l =>
    rw [(reverse_strip _ _ _ _ _ _ _ _).1,(reverse_strip _ _ _ _ _ _ _ _).2]
    exact .left (l.back env)
  | right l =>
    rw [exchange_mirror,exchange_mirror,(reverse_strip _ _ _ _ _ _ _ _).1,
      (reverse_strip _ _ _ _ _ _ _ _).2]
    exact .right (l.back env.swap)
  | cut h => rw [mirror,mirror,family_exchange,family_exchange];exact .cut (h.flip env)
  | restore h => rw [mirror,mirror,family_exchange,family_exchange];exact .restore (h.flip env)

theorem Journey.swap (path : Journey M A B e π ρ S Z) :
    Journey M A B e ρ π (exchange S) (exchange Z) := by
  induction path with
  | start => exact .start
  | more _ st sub ih =>
    unfold exchange at *
    rw [map_union,Finset.map_sdiff]
    exact .more ih st.swap (map_subset_map.mpr sub)

end OrderFour.Process
