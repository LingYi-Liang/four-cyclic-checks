import OrderFour.BothOpenings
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
variable {n : ℕ} (sched : Fin n → Visit p q a b (p^a*q^b) A B e)
    (ids : List (Fin n)) (order : ids.map sched=L) (all : ∀ i, i ∈ ids)

include order in
theorem opposite_order (env : Setting p q a b (p^a*q^b) A B) :
    ids.reverse.map (Visit.turn env ∘ sched)=L.reverse.map (Visit.turn env) := by
  rw [← List.map_map,List.map_reverse,order]

def indexedDiagram (env : Setting p q a b (p^a*q^b) A B) (path : CompleteTape h A B e H G L)
    (sched : Fin n → Visit p q a b (p^a*q^b) A B e)
    (ids : List (Fin n)) (order : ids.map sched=L) (all : ∀ i, i ∈ ids) (once : ids.Nodup) :
    Diagram h A B e where
  l := readMarks A B H
  r := readMarks A B G
  reached := path.reached env
  reverse := (path.mirror env).reached env.turn
  n := n
  front := entry env path sched ids order all
  back := entry env.turn (path.mirror env) (Visit.turn env ∘ sched) ids.reverse
    (opposite_order sched ids order env) (fun i => List.mem_reverse.mpr (all i))
  aligned := fun _ => ⟨rfl,rfl,rfl⟩
  split := fun i => (sched i).change.split
  journey := by
    intro x y
    obtain ⟨l,first,odd,via⟩ := entry_spec env path sched ids order x y
    have simple : (visits sched ids x.val y.val).Nodup := once.filter _
    have member (i) : i ∈ visits sched ids x.val y.val ↔
        (steps sched i).atCell x.val y.val := exposure all
    rw [first] at simple
    rw [first] at member
    exact ⟨l,simple,member,odd,via⟩

/-- Construct the two readings, the unfiltered prefixes on both
sides of every gate and the intervening odd paths on every cell. -/
def CompleteTape.diagram (env : Setting p q a b (p^a*q^b) A B) (path : CompleteTape h A B e H G L) :
    Diagram h A B e :=
  indexedDiagram env path L.get (List.finRange L.length) (List.map_get_finRange L)
    List.mem_finRange (List.nodup_finRange _)

theorem diagrams (h : Primes p q) (sp : Spectral A B) (two : B.card%4=2)
    (e : Bool) : Nonempty (Diagram h A B e) := by
  obtain ⟨H,G,L,path⟩ := marked_process h sp two e
  exact ⟨path.diagram (cyclic_setting h sp two)⟩

end OrderFour.Process
