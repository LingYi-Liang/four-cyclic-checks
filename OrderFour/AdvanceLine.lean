import OrderFour.Band
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {j : Fin a} {π : ZMod N →+* ZMod (p^a)} {i : Fin p} [NeZero p]


variable (d : Band A B D R W M q b e π j) (eq : N=4*M) (sz : M=p^a*q^b) (odd : Odd M)
    (cop : Nat.Coprime p q) (sp : Spectral A B)

include d eq sz odd cop sp in
theorem Band.equal (i : Fin p) : p*(part π R j.rev i).card=R.card := by
  have e0 := (d.next eq sz odd cop sp i).size.trans (d.old i).size.symm
  rw [d.width i,← mul_assoc,mul_comm _ p] at e0
  exact Nat.mul_right_cancel (card_pos.mpr (d.old i).nt) e0

def Band.line (d : Band A B D R W M q b e π j) (eq : N=4*M) (sz : M=p^a*q^b) (odd : Odd M)
    (cop : Nat.Coprime p q) (sp : Spectral A B) : History.Line (twisted (shearPhase e)) (digitsOf π) D R W j where
  parts := part π W j
  deeper := part π D j.rev
  x0 := d.x0
  y0 := d.y0
  inD := fun _ => filter_subset _ _
  rank := fun i => (d.old i).rank
  width := fun i => ⟨p,(d.width i).trans (mul_comm _ _)⟩
  next := by intro i;rw [d.rows,d.equal eq sz odd cop sp]
  occ := by intro i;rw [d.rows];exact (d.next eq sz odd cop sp i).nr
  row := by
    intro i x hx
    rw [d.rows] at hx
    exact ⟨d.left _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  col := d.right
  which := fun i y => mem_filter

variable {H : ZMod N → ZMod N → Finset (Fin a)}
variable {G : ZMod N → ZMod N → Finset (Fin b)}
variable {β : ZMod N → Atoms.Stream q} {u v : ℕ}

include d eq sz odd cop sp in
theorem Band.program (prime : p.Prime) (fp : Frozen (digitsOf π) R W H) (fq : Frozen β R W G) :
    Program M A B e (digitsOf π) β
      (batch fun i => box D R (part π W j i) H G u v)
      (batch fun i => box (part π D j.rev i) (part π R j.rev i) W
        (fun x y => insert j (H x y)) G (u+1) v) := by
  have occ (i : Fin p) := (d.next eq sz odd cop sp i).nr
  have fresh (x) (hx : x ∈ R) (y) (hy : y ∈ W) : j ∉ H x y := by
    intro test
    have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr prime.two_le
    obtain ⟨i,ni⟩ := exists_ne (digitsOf π x j.rev.val)
    obtain ⟨z,hz⟩ := occ i
    obtain ⟨hz,val⟩ := mem_filter.mp hz
    exact ni (val.symm.trans (fp x hx z hz y hy j test).2.symm)
  let f := d.line eq sz odd cop sp
  have g := Program.left (M:=M) (A:=A) (B:=B) (u:=u) (v:=v) f d.width fresh fp fq
  unfold History.Line.output at g
  simp only [f,Band.line,d.rows] at g
  exact g

end OrderFour.Advance
