import OrderFour.ReverseJourney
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

def work (S : Finset (Place N)) := ∑ j ∈ S, (j.col.l+j.col.r)

def doubles (S : Finset (Place N)) := ∑ j ∈ S, if 2 ∣ j.row.pts.card then 1 else 0

omit [NeZero N] [NeZero p] [NeZero q] in
theorem work_swap (S : Finset (Place N)) : work (exchange S)=work S := by
  rw [work,exchange,sum_map,work]
  exact sum_congr rfl fun _ _ => Nat.add_comm _ _

omit [NeZero N] [NeZero p] [NeZero q] in
theorem double_swap (S : Finset (Place N)) : doubles (exchange S)=doubles S := by
  rw [doubles,exchange,sum_map,doubles]
  rfl

omit [NeZero N] [NeZero p] [NeZero q] in
theorem replaced_sum (c : Place N → ℕ) (sub : U ⊆ S) (dis : Disjoint V (S \ U)) :
    (∑ j ∈ V ∪ (S \ U), c j)+(∑ j ∈ U, c j)=(∑ j ∈ S, c j)+∑ j ∈ V, c j := by
  rw [sum_union dis,add_assoc,sum_sdiff sub,add_comm]

variable (st : Action M A B e π ρ R T U V)

include st env in
theorem Action.balance (g : Stage p q a b A B e S) (sub : U ⊆ S) :
    work (V ∪ (S \ U))+work U=work S+work V ∧
    doubles (V ∪ (S \ U))+doubles U=doubles S+doubles V := by
  have clear := (st.apply_to env g sub).2
  exact ⟨replaced_sum _ sub clear,replaced_sum _ sub clear⟩

variable (s0 : StripMove q b M A B D W R T e π j s v)

include env s0 in
omit [NeZero q] in
theorem StripMove.less :
    work (family (rowStrip D W R T π j s v)) <
    work (family (colStrip D W R T π j s v)) := by
  rw [work,work,family_sum (s0.after_inj env),family_sum s0.before_inj]
  change (∑ _ : Fin p, (j.val+v)) < ∑ _ : Fin p, (j.val+1+v)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_lt_mul_of_pos_left (by omega) env.hp.pos

omit [NeZero p] [NeZero q] in
theorem Bypass.less {x y : Place N} (h : Bypass p q a b A B e x y) :
    work {y}<work {x} := by
  rw [work,work,sum_singleton,sum_singleton]
  have := h.orig.left
  have := h.orig.right
  have := h.dest.left
  have := h.dest.right
  have := h.one
  have := h.same
  omega

variable (t : Gate p q a b M A B D W e f g r s u v)

include t in
omit [NeZero p] [NeZero q] in
theorem Gate.level :
    work (family (rowGate D W f r s u v))=work (family (colGate D W g r s u v)) := by
  rw [work,work,family_sum t.row_inj,family_sum t.col_inj]
  rfl

include t env in
omit [NeZero p] [NeZero q] in
theorem Gate.fewer :
    doubles (family (rowGate D W f r s u v))<doubles (family (colGate D W g r s u v)) := by
  rw [doubles,doubles,family_sum t.row_inj,family_sum t.col_inj]
  have h : 2 ∣ D.card := ⟨_,t.step.equal_card false⟩
  have n (i) : ¬2 ∣ (half D f i).card := by
    have l := (Nat.odd_mul.mp (t.step.odd env.two i false)).1
    rw [Nat.odd_iff] at l;omega
  change (∑ i : Bool, if 2 ∣ (half D f i).card then 1 else 0) <
    (∑ _ : Bool, if 2 ∣ D.card then 1 else 0)
  simp [h,n]

end OrderFour.Process
