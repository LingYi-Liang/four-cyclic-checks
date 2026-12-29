import OrderFour.RawBinary
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool} {J : ZMod N → ZMod N → Prop}

variable {p q a b u v : ℕ}
variable {α : ZMod N → Atoms.Stream p} {β : ZMod N → Atoms.Stream q}
variable {L L' : ZMod N → Finset (Fin a)} {S S' : ZMod N → Finset (Fin b)}

variable {H H' : ZMod N → ZMod N → Finset (Fin a)}
variable {G G' : ZMod N → ZMod N → Finset (Fin b)}

open Filtering Histories Atoms
open scoped Classical
variable {τ : Perms p} {σ : Perms q}

/-- A path of unfiltered operations. No test permutation occurs in
the constructors. The two sorts of split have opposite directions.
Changes of schedule and reindexing are handled by multiset equality. -/
inductive Program (M : ℕ) (A B : Finset (ZMod N)) (e : Bool)
    (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q) :
    Multiset (Box N a b) → Multiset (Box N a b) → Prop
  | id (m) : Program M A B e α β m m
  | disjoint {m n} (step : Program M A B e α β m n) (l) :
      Program M A B e α β (m+l) (n+l)
  | trans {m n l} (s : Program M A B e α β m n) (t : Program M A B e α β n l) :
      Program M A B e α β m l
  | relabel {D R T : Finset (ZMod N)}
      {H H' : ZMod N → ZMod N → Finset (Fin a)}
      {G G' : ZMod N → ZMod N → Finset (Fin b)} {u v : ℕ}
      (same : ∀ x ∈ R, ∀ y ∈ T, H x y=H' x y ∧ G x y=G' x y) :
      Program M A B e α β {box D R T H G u v} {box D R T H' G' u v}
  | skip {D D' R T : Finset (ZMod N)}
      {H : ZMod N → ZMod N → Finset (Fin a)}
      {G : ZMod N → ZMod N → Finset (Fin b)} {u v : ℕ} (sub : D' ⊆ D) (fixed : R ⊆ D') :
      Program M A B e α β {box D R T H G u v} {box D' R T H G u v}
  | binary {D W : Finset (ZMod N)} {r t : ZMod N → Bool}
      {H : ZMod N → ZMod N → Finset (Fin a)}
      {G : ZMod N → ZMod N → Finset (Fin b)} {u v : ℕ} (gate : Switch M A B e D W r t)
      (fp : Frozen α D W H) (fq : Frozen β D W G) :
      Program M A B e α β (onCols D W t H G u v) (onRows D W r H G u v)
  | undo {D W : Finset (ZMod N)} {r t : ZMod N → Bool}
      {H : ZMod N → ZMod N → Finset (Fin a)}
      {G : ZMod N → ZMod N → Finset (Fin b)} {u v : ℕ} (gate : Switch M A B e D W r t)
      (fp : Frozen α D W H) (fq : Frozen β D W G) (width : W.card=2*p^u*q^v) :
      Program M A B e α β (onRows D W r H G u v) (onCols D W t H G u v)
  | left {D R T : Finset (ZMod N)}
      {H : ZMod N → ZMod N → Finset (Fin a)}
      {G : ZMod N → ZMod N → Finset (Fin b)} {u v : ℕ} {j : Fin a} (line : Line (twisted (shearPhase e)) α D R T j)
      (whole : ∀ i, T.card=p*(line.parts i).card)
      (fresh : ∀ x ∈ R, ∀ y ∈ T, j ∉ H x y)
      (fp : Frozen α R T H) (fq : Frozen β R T G) :
      Program M A B e α β (line.input H G u v) (line.output H G u v)
  | right {m n : Multiset (Box N a b)} {D R T : Finset (ZMod N)}
      {H : ZMod N → ZMod N → Finset (Fin a)}
      {G : ZMod N → ZMod N → Finset (Fin b)} {u v : ℕ} {j : Fin b} (line : Line (twisted (shearPhase e)) β D R T j)
      (whole : ∀ i, T.card=q*(line.parts i).card)
      (fresh : ∀ x ∈ R, ∀ y ∈ T, j ∉ G x y)
      (fp : Frozen α R T H) (fq : Frozen β R T G)
      (before : Multiset.map Box.swap m = line.input G H v u)
      (after : Multiset.map Box.swap n = line.output G H v u) :
      Program M A B e α β m n

theorem Program.filter [NeZero p] [NeZero q] {m n : Multiset (Box N a b)}
    (h : Primes p q) (eq : N=4*M) (sp : Spectral A B) (two : B.card%4=2)
    (s : Program M A B e α β m n) :
    Preserves A B (twisted (shearPhase e)) α β m n := by
  induction s with
  | id m => exact Preserves.id _ _ _ _ _ _
  | disjoint _ l ih => exact ih.add l
  | trans _ _ ih k => exact ih.trans k
  | relabel same => exact Preserves.relabel same _ _ _
  | skip sub fixed => exact Preserves.skip sub fixed _ _
  | binary gate fp fq => exact Preserves.split gate sp eq two fp fq _ _
  | undo gate fp fq size => exact Preserves.restore h gate sp eq size fp fq
  | left line _ fresh fp fq => exact Preserves.line line fresh fp fq _ _
  | right line _ fresh fp fq share target =>
    apply Preserves.swap
    rw [share,target]
    exact Preserves.line line fresh fq fp _ _

def source (A B : Finset (ZMod N)) (a b : ℕ) : Multiset (Box N a b) :=
  batch fun j : ↥B => box A A {j.val} (fun _ _ => ∅) (fun _ _ => ∅) 0 0

def sink (A B : Finset (ZMod N))
    (H : ZMod N → ZMod N → Finset (Fin a)) (G : ZMod N → ZMod N → Finset (Fin b))
    (u v : ℕ) := batch fun i : ↥A => box {i.val} {i.val} B H G u v

omit [NeZero N] in
theorem source_tracked (F : ZMod N → ZMod N → ℂ) (α : ZMod N → Atoms.Stream p)
    (β : ZMod N → Atoms.Stream q) : Tracked F α β (source A B a b) :=
  (Tracked.batch_iff _).mpr (fun i => Track.start _ _ _ _ i.val)

theorem source_filter (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    (τ : Perms p) (σ : Perms q) :
    (source A B a b).map (Box.filter α β τ σ) = Filtering.start A B := by
  rw [source,batch,Multiset.map_map,Filtering.start,packets]
  congr 1
  funext i
  let z := box A A {i.val} (fun _ _ => (∅ : Finset (Fin a)))
    (fun _ _ => (∅ : Finset (Fin b))) 0 0
  have eq : (z.filter α β τ σ).live = {i.val} := by
    ext y
    rw [Box.mem]
    simp [z,box,Box.pass,lineTest]
  change (z.filter α β τ σ) = Packet.mk A {i.val} 1
  change Packet.mk A _ (p^0*q^0)=_
  rw [pow_zero,pow_zero,one_mul]
  exact congrArg (fun W => Packet.mk A W 1) eq

end OrderFour.History
