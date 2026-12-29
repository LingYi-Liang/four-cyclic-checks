import OrderFour.AdvanceLine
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

variable {H : ZMod N → ZMod N → Finset (Fin a)}
variable {G : ZMod N → ZMod N → Finset (Fin b)}
variable {β : ZMod N → Atoms.Stream q} {u v : ℕ}

include d eq sz odd cop sp in
theorem Band.program_right (prime : p.Prime) (fp : Frozen (digitsOf π) R W H) (fq : Frozen β R W G) :
    Program M A B e β (digitsOf π)
      (batch fun i => box D R (part π W j i) G H v u)
      (batch fun i => box (part π D j.rev i) (part π R j.rev i) W G
        (fun x y => insert j (H x y)) v (u+1)) := by
  have occ (i : Fin p) := (d.next eq sz odd cop sp i).nr
  have fresh (x) (hx : x ∈ R) (y) (hy : y ∈ W) : j ∉ H x y := by
    intro test
    have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr prime.two_le
    obtain ⟨i,ni⟩ := exists_ne (digitsOf π x j.rev.val)
    obtain ⟨z,hz⟩ := occ i
    obtain ⟨hz,val⟩ := mem_filter.mp hz
    exact ni (val.symm.trans (fp x hx z hz y hy j test).2.symm)
  let f := d.line eq sz odd cop sp
  refine Program.right (u:=v) (v:=u) f d.width fresh fq fp ?_ ?_
  · rw [History.Line.input,batch,batch,Multiset.map_map];rfl
  · rw [History.Line.output,batch,batch,Multiset.map_map]
    congr 1
    funext i
    dsimp only [f,Band.line,Box.swap,box,Function.comp_apply]
    rw [d.rows]

omit [NeZero N] [NeZero p] in
theorem before_frozen {α : ZMod N → Atoms.Stream p} {n : ℕ}
    (same : ∀ x ∈ R, ∀ z ∈ R, prefixOf (α x) n = prefixOf (α z) n)
    (early : ∀ x ∈ R, ∀ y ∈ W, ∀ i ∈ H x y, i.rev.val < n) :
    Frozen α R W H := by
  intro x hx z hz y hy i hi
  have e := same x hx z hz
  have lt := early x hx y hy i hi
  refine ⟨?_,prefix_agree e lt⟩
  have l := List.suffix_iff_eq_drop.mp (prefix_suffix (α x) lt.le)
  have r := List.suffix_iff_eq_drop.mp (prefix_suffix (α z) lt.le)
  simp only [prefix_length] at l r
  rw [e] at l
  exact l.trans r.symm

end OrderFour.Advance
