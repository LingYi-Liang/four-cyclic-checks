import OrderFour.OpeningVisits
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

include env path order in
theorem start_visit (x : ↥A) (y : ↥B) :
    ∃ i rest, visits sched ids x.val y.val=i::rest ∧
      Odd ((steps sched i).colBefore y.val).card ∧ Passage (steps sched) x.val y.val (i::rest) := by
  unfold CompleteTape at path
  exact path.first env order x y

def entryIndex (env : Setting p q a b (p^a*q^b) A B) (path : CompleteTape h A B e H G L)
    (sched : Fin n → Visit p q a b (p^a*q^b) A B e) (ids : List (Fin n)) (order : ids.map sched=L)
    (x : ↥A) (y : ↥B) := Classical.choose (start_visit env path sched ids order x y)

include env path order in
theorem entry_spec (x : ↥A) (y : ↥B) :
    let i := entryIndex env path sched ids order x y
    ∃ rest, visits sched ids x.val y.val=i::rest ∧
      Odd ((steps sched i).colBefore y.val).card ∧ Passage (steps sched) x.val y.val (i::rest) :=
  Classical.choose_spec (start_visit env path sched ids order x y)

include order all in
theorem in_log (i : Fin n) : sched i ∈ L := order ▸ List.mem_map_of_mem (all i)

def entry (env : Setting p q a b (p^a*q^b) A B) (path : CompleteTape h A B e H G L)
    (sched : Fin n → Visit p q a b (p^a*q^b) A B e)
    (ids : List (Fin n)) (order : ids.map sched=L) (all : ∀ i, i ∈ ids) :
    Entrance h e (readMarks A B H) (readMarks A B G) n where
  cuts := fun i => atCut env path (sched i) (in_log sched ids order all i)
  atRow := entryIndex env path sched ids order
  left := fun i => (sched i).r
  right := fun i => (sched i).s
  member := by
    intro x y
    obtain ⟨l,eq,_⟩ := entry_spec env path sched ids order x y
    exact (exposure (sched:=sched) (i:=entryIndex env path sched ids order x y)
      (x:=x.val) (y:=y.val) all).mp (by rw [eq];exact List.mem_cons_self)
  initial := by
    intro y
    have p := path
    unfold CompleteTape at p
    apply p.initial env order y (choose:=fun x => entryIndex env path sched ids order x y)
    intro x _
    obtain ⟨l,eq,_⟩ := entry_spec env path sched ids order x y
    exact ⟨l,eq⟩
  columns := by
    intro i y hy w hw
    have g := (sched i).place
    have s := g.col.common hy hw
    have a0 := g.left
    have b0 := g.right
    have u := common_prefix (firstAxis h) env.divleft (show (sched i).u ≤ a by omega) s.1
    have v := common_prefix (secondAxis h) env.swap.divleft (show (sched i).v ≤ b by omega) s.2
    rw [show a-(sched i).r=(sched i).u by omega,show b-(sched i).s=(sched i).v by omega]
    exact ⟨u,v⟩
  rows := by
    intro i x hx z hz
    have g := (sched i).place
    have dl := Nat.le.intro g.left
    have dr := Nat.le.intro g.right
    refine (g.row.full x hx z hz).trans ⟨fun h0 => ?_,fun h0 => ?_⟩
    · exact ⟨common_prefix (firstAxis h) env.divleft dl h0.1,
        common_prefix (secondAxis h) env.swap.divleft dr h0.2⟩
    exact ⟨same_from_digits (firstAxis h) dl h0.1,same_from_digits (secondAxis h) dr h0.2⟩

end OrderFour.Process
