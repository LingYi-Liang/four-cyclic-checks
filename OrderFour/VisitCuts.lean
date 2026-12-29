import OrderFour.LocateVisit
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
open Tiling Terminal
variable {p q a b : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Cyclic p q a b)} {S U V : Finset (Place (4*p^a*q^b))}
variable {π : Cyclic p q a b →+* ZMod (p^a)} {ρ : Cyclic p q a b →+* ZMod (q^b)}
variable (h : Primes p q)

variable {H : Marks (4*p^a*q^b) a} {G : Marks (4*p^a*q^b) b}
variable {L K : Log p q a b (p^a*q^b) A B e}

variable {h} (env : Setting p q a b (p^a*q^b) A B)
    (path : CompleteTape h A B e H G L)

variable {d : Visit p q a b (p^a*q^b) A B e}

include env path in
theorem CompleteTape.visit (m : d ∈ L) :
    Arrives h A B e d.change.rows d.change.cols d.change.cg
      (before H d.r) (before G d.s) := by
  unfold CompleteTape at path
  obtain ⟨rest,pre⟩ := path.at_visit env m
  exact ⟨_,_,rest,pre⟩

/-- The two unfiltered prefixes meet the same gate. The masks at
this gate partition the final digit positions at its two depths. -/
def atCut (env : Setting p q a b (p^a*q^b) A B) (path : CompleteTape h A B e H G L)
    (d : Visit p q a b (p^a*q^b) A B e) (m : d ∈ L) :
    Cut h e (readMarks A B H) (readMarks A B G) where
  rows := d.change.rows
  cols := d.change.cols
  rg := d.change.rg
  cg := d.change.cg
  gate := d.change.gate
  preL := before H d.r
  preR := before G d.s
  postL := before (backward H) d.u
  postR := before (backward G) d.v
  before := path.visit env m
  after := by
    have rev := path.mirror env
    have occ : d.turn env ∈ L.reverse.map (Visit.turn env) :=
      List.mem_map.mpr ⟨_,List.mem_reverse.mpr m,rfl⟩
    exact rev.visit env.turn occ
  fixedPre := d.place.frozen (π:=firstAxis h) (ρ:=secondAxis h) env
  fixedPost := (d.place.flip env).frozen (π:=firstAxis h) (ρ:=secondAxis h) env.turn
  masks := fun x y _ _ =>
    ⟨split_positions H d.place.left x.val y.val,split_positions G d.place.right x.val y.val⟩

theorem recovered_change (m : d ∈ L) :
    (atCut env path d m).change d.change.split=d.change := rfl

end OrderFour.Process
