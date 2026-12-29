import OrderFour.PaintChange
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

variable (st : StripMove q b M A B D W R T e π j s v)
include env st

omit [NeZero q] in
theorem StripMove.factors (i : Fin p) :
    (part π T j i).card=(part π T j 0).card ∧
    T.card.factorization p=(part π T j 0).card.factorization p+1 ∧
    T.card.factorization q=(part π T j 0).card.factorization q := by
  have d := st.band.width 0
  have k := Nat.mul_left_cancel env.hp.pos ((st.band.width i).symm.trans d)
  have pos := (card_pos.mpr (st.band.old 0).nt).ne'
  refine ⟨k,?_⟩
  have neq := (env.hp.coprime_iff_not_dvd.mp env.cop)
  have n : p≠q := by rintro rfl;exact neq dvd_rfl
  rw [d,Nat.factorization_mul env.hp.ne_zero pos,env.hp.factorization]
  simp [n.symm,add_comm]

theorem StripMove.encode (on : Signal H j.rev.val true R T) :
    Program M A B e (digitsOf π) (digitsOf ρ)
      (paint p q H G (family (colStrip D W R T π j s v)))
      (paint p q H G (family (rowStrip D W R T π j s v))) := by
  let m := (part π T j 0).card
  have fp := st.row.frozen env.divleft j.rev.isLt.le st.band.sub H π T
  have fq := st.row.exchange.frozen env.swap.divleft
    (Nat.le.intro st.total) st.band.sub G ρ T
  have t := st.band.program (u:=m.factorization p) (v:=m.factorization q) env.eq env.sz
    env.odd env.cop env.sp env.hp fp fq
  rw [paint_family st.before_inj,paint_family (st.after_inj env)]
  have e1 : (fun i => ink p q H G (colStrip D W R T π j s v i)) =
      (fun i => box D R (part π T j i) (OrderFour.Process.before H j.rev.val) (OrderFour.Process.before G s)
        (m.factorization p) (m.factorization q)) := by
    funext i
    change box D R (part π T j i) (OrderFour.Process.before H j.rev.val) (OrderFour.Process.before G s) ((part π T j i).card.factorization p)
      ((part π T j i).card.factorization q)=_
    rw [(st.factors env i).1]
  rw [e1]
  refine t.trans (program_batch (fun i => ?_))
  have right := (st.factors env 0).2
  change Program _ _ _ _ _ _ {_} {box (part π D j.rev i) (part π R j.rev i) T
    (OrderFour.Process.before H (j.rev.val+1)) (OrderFour.Process.before G s) (T.card.factorization p) (T.card.factorization q)}
  rw [right.1,right.2]
  exact Program.relabel (fun _ hx _ hy => ⟨on.mark (mem_filter.mp hx).1 hy,rfl⟩)

end OrderFour.Process
