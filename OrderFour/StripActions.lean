import OrderFour.BlockSections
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

structure Setting (p q a b M : ℕ) (A B : Finset (ZMod N)) : Prop where
  hp : p.Prime
  hq : q.Prime
  op : Odd p
  oq : Odd q
  cop : Nat.Coprime p q
  eq : N=4*M
  sz : M=p^a*q^b
  sp : Spectral A B
  two : B.card%4=2

variable (env : Setting p q a b M A B)
include env

omit [NeZero p] [NeZero q] in
theorem Setting.swap : Setting q p b a M A B :=
  ⟨env.hq,env.hp,env.oq,env.op,env.cop.symm,env.eq,env.sz.trans (mul_comm _ _),env.sp,env.two⟩

omit [NeZero p] [NeZero q] in
theorem Setting.turn : Setting p q a b M B A :=
  {env with sp := env.sp.symm,two := by rw [env.sp.2.1,env.two]}

omit [NeZero p] [NeZero q] in
theorem Setting.divleft : p^a ∣ N := by
  rw [env.eq,env.sz];exact dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _

omit [NeZero p] [NeZero q] in
theorem Setting.odd : Odd M := by
  rw [env.sz];exact env.op.pow.mul env.oq.pow

omit env

/-- A full odd step on the first axis. The displayed row parent
is before the read and the column parent is after the read. -/
structure StripMove (q b M : ℕ) (A B D W R T : Finset (ZMod N)) (e : Bool)
    (π : ZMod N →+* ZMod (p^a)) (j : Fin a) (s v : ℕ) where
  row : Root p q j.rev.val s A D
  col : Root p q j.val v B W
  total : s+v=b
  small : T ⊆ W
  band : Band A B D R T M q b e π j

def colStrip (D W R T : Finset (ZMod N)) (π : ZMod N →+* ZMod (p^a)) (j : Fin a)
    (s v : ℕ) := verticalFamily ⟨j.rev.val,s,D,R⟩ (j.val+1) v
      (part π W j) T (fun x => digitsOf π x j.val)

def rowStrip (D W R T : Finset (ZMod N)) (π : ZMod N →+* ZMod (p^a)) (j : Fin a)
    (s v : ℕ) := horizontalFamily ⟨j.val,v,W,T⟩ (j.rev.val+1) s
      (part π D j.rev) R (fun x => digitsOf π x j.rev.val)

variable (st : StripMove q b M A B D W R T e π j s v)

def StripMove.back (env : Setting p q a b M A B) (st : StripMove q b M A B D W R T e π j s v) :
    StripMove q b M B A W D T R e π j.rev v s where
  row := by rw [Fin.rev_rev];exact st.col
  col := st.row
  total := (Nat.add_comm _ _).trans st.total
  small := st.band.sub
  band := st.band.reverse env.eq env.sz env.odd env.cop env.sp st.small

include st
omit [NeZero q] in
theorem StripMove.before_inj : Function.Injective (colStrip D W R T π j s v) :=
  vertical_inj _ _ _ _ (fun i => (st.band.old i).nt)

include env

omit [NeZero q] in
theorem StripMove.after_inj : Function.Injective (rowStrip D W R T π j s v) :=
  horizontal_inj _ _ _ _ (fun i => (st.band.next env.eq env.sz env.odd env.cop env.sp i).nr)

omit [NeZero q] in
theorem StripMove.before :
    SectionAt p q a b A B e R T (family (colStrip D W R T π j s v)) := by
  apply column_section (d:=⟨j.rev.val,s,D,R⟩) (roots:=part π W j)
    (f:=fun x => digitsOf π x j.val) (u:=j.val+1) (v:=v)
  · exact ⟨st.band.sub,st.row⟩
  · exact fun i => ⟨filter_subset_filter (fun y => digitsOf π y j.val=i) st.small,st.col.child env.divleft i⟩
  · change j.rev.val+(j.val+1)=a;rw [Fin.val_rev];omega
  · exact st.total
  exact st.band.old

omit [NeZero q] in
theorem StripMove.after :
    SectionAt p q a b A B e R T (family (rowStrip D W R T π j s v)) := by
  apply row_section (d:=⟨j.val,v,W,T⟩) (roots:=part π D j.rev)
    (f:=fun x => digitsOf π x j.rev.val) (u:=j.rev.val+1) (v:=s)
  · exact ⟨st.small,st.col⟩
  · exact fun i => ⟨filter_subset_filter (fun x => digitsOf π x j.rev.val=i) st.band.sub,st.row.child env.divleft i⟩
  · change j.rev.val+1+j.val=a;rw [Fin.val_rev];omega
  · exact st.total
  exact st.band.next env.eq env.sz env.odd env.cop env.sp

end OrderFour.Process
