import OrderFour.TrackLine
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

open Histories Atoms Filtering
open scoped Classical

/-- An unfiltered packet. The masks use column-side indices.
The same physical labels are retained throughout a run. -/
structure Box (N a b : ℕ) where
  parent : Finset (ZMod N)
  rows : Finset (ZMod N)
  cols : Finset (ZMod N)
  l : ZMod N → ZMod N → Finset (Fin a)
  r : ZMod N → ZMod N → Finset (Fin b)
  u : ℕ
  v : ℕ

def box (D R T : Finset (ZMod N)) (H : ZMod N → ZMod N → Finset (Fin a))
    (G : ZMod N → ZMod N → Finset (Fin b)) (u v : ℕ) : Box N a b :=
  ⟨D,R,T,H,G,u,v⟩

def Box.tracked (F : ZMod N → ZMod N → ℂ) (α : ZMod N → Atoms.Stream p)
    (β : ZMod N → Atoms.Stream q) (z : Box N a b) :=
  Track F z.parent z.rows z.cols α β z.l z.r z.u z.v

def Frozen (α : ZMod N → Atoms.Stream p) (D T : Finset (ZMod N))
    (H : ZMod N → ZMod N → Finset (Fin a)) :=
  ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ T, ∀ i ∈ H x y,
    prefixOf (α x) i.rev.val = prefixOf (α z) i.rev.val ∧
    α x i.rev.val = α z i.rev.val

def lineTest (α : ZMod N → Atoms.Stream p) (τ : Perms p) (x y : ZMod N)
    (S : Finset (Fin a)) :=
  ∀ i ∈ S, τ (prefixOf (α x) i.rev.val) (prefixOf (α y) i.val)
      (α x i.rev.val) = α y i.val

omit [NeZero N] in
theorem read_flip (α : ZMod N → Atoms.Stream p) (τ : Perms p) (x y : ZMod N)
    (S : Finset (Fin a)) :
    lineTest α τ x y (OrderFour.Pure.flip S) ↔ Test τ (α x) (α y) S := by
  constructor
  · intro t i hi
    simpa using t i.rev (OrderFour.Pure.mem_flip.mpr (by simpa))
  · intro t k hk
    simpa using t k.rev (OrderFour.Pure.mem_flip.mp hk)

def Box.pass (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    (τ : Perms p) (σ : Perms q) (z : Box N a b) (x y : ZMod N) :=
  lineTest α τ x y (z.l x y) ∧ lineTest β σ x y (z.r x y)

def Box.filter (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    (τ : Perms p) (σ : Perms q) (z : Box N a b) : Packet N :=
  ⟨z.rows,z.cols.filter (fun y => ∀ x ∈ z.rows, z.pass α β τ σ x y),p^z.u*q^z.v⟩

def Box.frozen (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    (z : Box N a b) :=
  Frozen α z.rows z.cols z.l ∧ Frozen β z.rows z.cols z.r

variable {τ : Perms p} {σ : Perms q} {z : Box N a b}

omit [NeZero N] in
theorem Frozen.move (h : Frozen α R T H) {x z y : ZMod N} (hx : x ∈ R) (hz : z ∈ R)
    (hy : y ∈ T) (marks : H x y=H z y) (t : lineTest α τ x y (H x y)) :
    lineTest α τ z y (H z y) := by
  rw [← marks]
  intro i hi
  obtain ⟨l,r⟩ := h x hx z hz y hy i hi
  rw [← l,← r];exact t _ hi

theorem Box.live (frozen : Box.frozen α β z) (past : Box.tracked F α β z)
    {x y} (hx : x ∈ z.rows) :
    y ∈ (z.filter α β τ σ).live ↔ y ∈ z.cols ∧ z.pass α β τ σ x y := by
  rw [Box.filter]
  change y ∈ z.cols.filter _ ↔ _
  rw [mem_filter]
  constructor
  · exact fun t => ⟨t.1,t.2 x hx⟩
  · rintro ⟨hy,hp,hq⟩
    refine ⟨hy,fun z' hz => ?_⟩
    have eq := past.same _ hx _ hz _ hy
    exact ⟨frozen.1.move hx hz hy eq.1 hp,frozen.2.move hx hz hy eq.2 hq⟩

theorem Box.sub (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    (τ : Perms p) (σ : Perms q) (z : Box N a b) :
    (z.filter α β τ σ).live ⊆ z.cols := filter_subset _ _

end OrderFour.History
