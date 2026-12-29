import OrderFour.PaintRight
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

omit [NeZero N] [NeZero p] [NeZero q] in
theorem batch_bool (f : Bool → Box N a b) : batch f={f false,f true} := by
  have eq : (univ : Finset Bool)={false,true} := by decide
  rw [batch,eq,insert_val_of_notMem (by decide),Multiset.map_cons,singleton_val,Multiset.map_singleton]
  rfl

omit [NeZero N] [NeZero p] [NeZero q] in
theorem odd_position (op : Odd p) {k : ℕ} (pos : 0<k) :
    (2*k).factorization p=k.factorization p := by
  have ne : p≠2 := by rintro rfl;rw [Nat.odd_iff] at op;omega
  rw [Nat.factorization_mul (by decide) pos.ne',Nat.prime_two.factorization]
  simp [ne.symm]

variable (gate : Gate p q a b M A B D W e f g r s u v)
include gate

omit [NeZero p] [NeZero q] in
theorem Gate.paint_rows :
    paint p q H G (family (rowGate D W f r s u v))=
    onRows D W f (before H r) (before G s) (W.card.factorization p) (W.card.factorization q) := by
  rw [paint_family gate.row_inj,batch_bool]
  rfl

include env
omit [NeZero p] [NeZero q] in
theorem Gate.paint_cols :
    paint p q H G (family (colGate D W g r s u v))=
    onCols D W g (before H r) (before G s) (W.card.factorization p) (W.card.factorization q) := by
  have k (i) : ink p q H G (colGate D W g r s u v i)=box D D (half W g i)
      (before H r) (before G s) (W.card.factorization p) (W.card.factorization q) := by
    have z := card_pos.mpr (gate.step.cols i).nt
    rw [(gate.step.reverse env.sp env.eq).equal_card i,odd_position env.op z,
      odd_position env.oq z]
    rfl
  rw [paint_family gate.col_inj,batch_bool,k,k];rfl

omit [NeZero p] [NeZero q] in
theorem Gate.recorded_width (size : Sizes p q (family (rowGate D W f r s u v))) :
    W.card=2*p^(W.card.factorization p)*q^(W.card.factorization q) := by
  have sz : Sized p q r s W.card := size _ (in_family _ false)
  have one := (gate.step.reverse env.sp env.eq).equal_card false
  obtain ⟨i,_,k,_,m⟩ := sz.even env.op env.oq ⟨_,one⟩
  have hp := env.hp.ne_zero
  have hq := env.hq.ne_zero
  have ne : p≠q := fun h => (env.hp.coprime_iff_not_dvd.mp env.cop) (h ▸ dvd_rfl)
  rw [m,odd_position env.op (by positivity),odd_position env.oq (by positivity),
    Nat.factorization_mul (pow_ne_zero _ hp) (pow_ne_zero _ hq),
    env.hp.factorization_pow,env.hq.factorization_pow]
  simp [ne,ne.symm,mul_assoc]

end OrderFour.Process
