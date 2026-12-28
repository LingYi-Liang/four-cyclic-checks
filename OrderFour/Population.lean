import OrderFour.StreamCounts
import OrderFour.Capacity

/- The reached-node axioms force the root population. In particular
a stopping model on a nonempty pair does not need an extra input
cardinality or a divisibility assumption. -/
set_option autoImplicit false
namespace OrderFour.Histories
variable {p q u v k : ℕ}
variable {M : Word p → Word q → ℕ} {H : Trace p → Trace q → Prop}

theorem Axis.root (ax : Axis p q u M H) {a b} (h : H a b) :
    ∃ t, t <:+ b ∧ H [] t := by
  induction a generalizing b with
  | nil => exact ⟨_,List.suffix_rfl,h⟩
  | cons e a ih =>
    obtain ⟨i,s⟩ := e
    obtain ⟨z,le,hz,_⟩ := ax.prior h List.suffix_rfl
    obtain ⟨r,lr,hr⟩ := ih hz
    exact ⟨r,lr.trans le,hr⟩

theorem Readings.root (r : Readings p q u v k M H) {a b} (h : H a b) :
    M [] [] = k*p^u*q^v := by
  obtain ⟨_,_,hz⟩ := r.left.root h
  obtain ⟨t,le,ht⟩ := r.right.root hz
  have e := le.eq_of_length_le (Nat.zero_le _)
  subst t
  simpa only [digits,List.map_nil,weight,Nat.sub_zero] using r.node ht

end OrderFour.Histories

namespace OrderFour.Atoms
variable {X Y : Type*} [Fintype X] {p q u v : ℕ} {P : Uniform.Cuts X Y}

theorem Model.population (r : Model p q u v P) (x : X) (y : Y) :
    Fintype.card X = 2*p^u*q^v := by
  have e := r.data.root (r.reached x y)
  rwa [root_bucket,Finset.card_univ] at e

end OrderFour.Atoms
