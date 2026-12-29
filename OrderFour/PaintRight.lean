import OrderFour.PaintStrip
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

theorem StripMove.encode_right (on : Signal H j.rev.val true R T) :
    Program M A B e (digitsOf ρ) (digitsOf π)
      (paint q p G H (exchange (family (colStrip D W R T π j s v))))
      (paint q p G H (exchange (family (rowStrip D W R T π j s v)))) := by
  let m := (part π T j 0).card
  have fp := st.row.frozen env.divleft j.rev.isLt.le st.band.sub H π T
  have fq := st.row.exchange.frozen env.swap.divleft
    (Nat.le.intro st.total) st.band.sub G ρ T
  have t := st.band.program_right (u:=m.factorization p) (v:=m.factorization q) env.eq env.sz
    env.odd env.cop env.sp env.hp fp fq
  rw [exchange,exchange,family_exchange,family_exchange,
    paint_family (f:=fun i => (across N) (colStrip D W R T π j s v i)) ((across N).injective.comp st.before_inj),
    paint_family (f:=fun i => (across N) (rowStrip D W R T π j s v i)) ((across N).injective.comp (st.after_inj env))]
  have e1 : (fun i => ink q p G H ((across N) (colStrip D W R T π j s v i))) =
      (fun i => box D R (part π T j i) (OrderFour.Process.before G s) (OrderFour.Process.before H j.rev.val)
        (m.factorization q) (m.factorization p)) := by
    funext i
    change box D R (part π T j i) (OrderFour.Process.before G s) (OrderFour.Process.before H j.rev.val) ((part π T j i).card.factorization q)
      ((part π T j i).card.factorization p)=_
    rw [(st.factors env i).1]
  rw [e1]
  refine t.trans (program_batch (fun i => ?_))
  have right := (st.factors env 0).2
  change Program _ _ _ _ _ _ {_} {box (part π D j.rev i) (part π R j.rev i) T
    (OrderFour.Process.before G s) (OrderFour.Process.before H (j.rev.val+1)) (T.card.factorization q) (T.card.factorization p)}
  rw [right.1,right.2]
  exact Program.relabel (fun _ hx _ hy => ⟨rfl,on.mark (mem_filter.mp hx).1 hy⟩)


end OrderFour.Process
