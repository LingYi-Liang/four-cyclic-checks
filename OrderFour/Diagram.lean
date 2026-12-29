import OrderFour.Entrance
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Tiling.Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

open Histories Atoms Tiling
variable {D W : Finset (Cyclic p q a b)}
variable {c t : Cyclic p q a b → Bool}
variable {H H' : Cyclic p q a b → Cyclic p q a b → Finset (Fin a)}
variable {G G' : Cyclic p q a b → Cyclic p q a b → Finset (Fin b)}
variable {τ : Perms p} {σ : Perms q}


variable {x z : ↥A} {y w : ↥B}

open Terminal
variable {n : ℕ}

/-- Arrival at the last odd depth, prior to any necessary final
switches. Counts and marks can vary from box to box. -/
def Reached (h : Primes p q) (e : Bool) (l : ↥A → ↥B → Finset (Fin a))
    (r : ↥A → ↥B → Finset (Fin b)) : Prop :=
  ∃ (n : ℕ) (D P Q : Fin n → Finset (Cyclic p q a b))
      (H : Fin n → Cyclic p q a b → Cyclic p q a b → Finset (Fin a))
      (G : Fin n → Cyclic p q a b → Cyclic p q a b → Finset (Fin b))
      (m k : Fin n → ℕ),
    Partition A B (twisted (shearPhase e)) P Q ∧
    (∀ i, P i ⊆ D i) ∧
    (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, Same p a x y ∧ Same q b x y) ∧
    (∀ i, ∀ x ∈ P i, ∀ y ∈ Q i, H i x y=extendMask l x y ∧ G i x y=extendMask r x y) ∧
    Program (p^a*q^b) A B e (lettersP h) (lettersQ h)
      (source A B a b) (batch (raw D P Q H G m k))

theorem Reached.sweep (g : Reached h e l r) (sp : Spectral A B) (two : B.card%4=2) :
    ∃ u v, B.card=2*p^u*q^v ∧ Sweep h e u v l r := by
  obtain ⟨n,D,P,Q,H,G,m,k,part,sub,labels,marks,arrive⟩ := g
  have last : LastStage h A B e P Q :=
    ⟨sp,two,part,fun i => together h (fun x hx y hy => (labels i x hx y hy).1)
      (fun x hx y hy => (labels i x hx y hy).2)⟩
  exact last.complete sub marks arrive

def Cut.change (d : Cut h e l r) (forward : Bool) : Change (p^a*q^b) A B e :=
  ⟨d.rows,d.cols,d.rg,d.cg,forward,d.gate⟩

/-- A single collection of binary cuts supplies both orientations.
Time order is recorded per cell. The two endpoint trees refer to
this same collection. -/
structure Diagram (h : Primes p q) (A B : Finset (Cyclic p q a b)) (e : Bool) where
  l : ↥A → ↥B → Finset (Fin a)
  r : ↥A → ↥B → Finset (Fin b)
  reached : Reached h e l r
  reverse : Reached h e (turn l) (turn r)
  n : ℕ
  front : Entrance h e l r n
  back : Entrance h e (turn l) (turn r) n
  aligned : ∀ i, (back.cuts i).rows=(front.cuts i).cols ∧
    (back.cuts i).cols=(front.cuts i).rows ∧ (back.cuts i).cg=(front.cuts i).rg
  split : Fin n → Bool
  journey : ∀ x y, let C := fun i => (front.cuts i).change (split i)
                   let k := front.atRow x y
                   ∃ l : List (Fin n), (k::l).Nodup ∧
                     (∀ j, j ∈ k::l ↔ (C j).atCell x.val y.val) ∧
                     Odd ((C k).colBefore y.val).card ∧ Passage C x.val y.val (k::l)

variable (d : Diagram h A B e)

def Diagram.routes : Routes (p^a*q^b) A B e where
  n := d.n
  step := fun i => (d.front.cuts i).change (d.split i)
  first := d.front.atRow
  path := d.journey

theorem Diagram.reverse_read (sp : Spectral A B) (two : B.card%4=2) (y : ↥B) (x : ↥A) :
    (!d.routes.polar x y)=decide (ByLow (d.back.cuts (d.back.atRow y x)).cols
      (d.back.cuts (d.back.atRow y x)).cg) := by
  let i := d.back.atRow y x
  have eq := Nat.mul_assoc 4 (p^a) (q^b)
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  obtain ⟨a,b,c⟩ := d.aligned i
  have hit : (d.routes.step i).atCell x.val y.val := by
    obtain ⟨yq,xp⟩ := d.back.member y x
    rw [a] at yq
    rw [b] at xp
    exact ⟨xp,yq⟩
  rw [← d.routes.constant sp eq odd two x y i hit,b,c]
  let t := d.front.cuts i
  change (!decide (ByLow t.cols t.cg))=decide (ByLow t.rows t.rg)
  by_cases hi : ByLow t.cols t.cg
  · simp [hi,t.gate.unique sp eq two hi]
  · simp [hi,(t.gate.directions sp eq odd).resolve_right hi]

include d in
theorem Diagram.schedule (sp : Spectral A B) (two : B.card%4=2) :
    Nonempty (Schedule h A B e) := by
  obtain ⟨i,j,eq,run⟩ := d.reached.sweep sp two
  obtain ⟨k,t,m,run'⟩ := d.reverse.sweep sp.symm (by rw [sp.2.1];exact two)
  obtain ⟨rfl,rfl⟩ := same_counts h (eq.symm.trans (sp.2.1.symm.trans m))
  exact ⟨⟨i,j,d.routes.polar,d.l,d.r,d.routes.ledger sp (Nat.mul_assoc _ _ _) two,
    d.front.stops run (fun _ _ => rfl),d.back.stops run' (d.reverse_read sp two)⟩⟩

end OrderFour.History
