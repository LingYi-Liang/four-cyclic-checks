import OrderFour.Packets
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

def Common (D W : Finset (ZMod N))
    (H : ZMod N → ZMod N → Finset (Fin a)) (G : ZMod N → ZMod N → Finset (Fin b)) :=
  ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ W, H x y=H z y ∧ G x y=G z y

theorem Box.mem {h : Box N a b} {y : ZMod N} :
    y ∈ (h.filter α β τ σ).live ↔ y ∈ h.cols ∧ ∀ x ∈ h.rows, h.pass α β τ σ x y :=
  mem_filter

theorem restrict_cols (D W T : Finset (ZMod N)) (t : T ⊆ W) (u v : ℕ)
    (H : ZMod N → ZMod N → Finset (Fin a)) (G : ZMod N → ZMod N → Finset (Fin b)) :
    ((box D D T H G u v).filter α β τ σ).live =
    ((box D D W H G u v).filter α β τ σ).live ∩ T := by
  ext y
  rw [mem_inter]
  rw [Box.mem,Box.mem]
  dsimp only [box,Box.pass]
  exact ⟨fun h => ⟨⟨t h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem restrict_rows (same : Common D W H G) (fp : Frozen α D W H) (fq : Frozen β D W G)
    (ne : R.Nonempty) (sub : R ⊆ D) (u v : ℕ) :
    ((box D R W H G u v).filter α β τ σ).live =
    ((box D D W H G u v).filter α β τ σ).live := by
  ext y
  rw [Box.mem,Box.mem]
  dsimp only [box,Box.pass]
  obtain ⟨x,hx⟩ := ne
  constructor
  · rintro ⟨hy,test⟩
    refine ⟨hy,fun z hz => ?_⟩
    have eq := same _ (sub hx) _ hz _ hy
    exact ⟨fp.move (sub hx) hz hy eq.1 (test _ hx).1,
           fq.move (sub hx) hz hy eq.2 (test _ hx).2⟩
  · exact fun h => ⟨h.1,fun z hz => h.2 z (sub hz)⟩

def onCols (D W : Finset (ZMod N)) (t : ZMod N → Bool)
    (H : ZMod N → ZMod N → Finset (Fin a)) (G : ZMod N → ZMod N → Finset (Fin b))
    (u v : ℕ) : Multiset (Box N a b) :=
  {box D D (half W t false) H G u v,box D D (half W t true) H G u v}

def onRows (D W : Finset (ZMod N)) (r : ZMod N → Bool)
    (H : ZMod N → ZMod N → Finset (Fin a)) (G : ZMod N → ZMod N → Finset (Fin b))
    (u v : ℕ) : Multiset (Box N a b) :=
  {box D (half D r false) W H G u v,box D (half D r true) W H G u v}

theorem binary_run (gate : Switch M A B e D W r t)
    (fp : Frozen α D W H) (fq : Frozen β D W G) (same : Common D W H G)
    (τ : Perms p) (σ : Perms q) (u v : ℕ) :
    let f := Box.filter α β τ σ
    let m := (onCols D W t H G u v).map f
    let n := (onRows D W r H G u v).map f
    Run A B (twisted (shearPhase e)) m n ∧ Run A B (twisted (shearPhase e)) n m := by
  let Z := box D D W H G u v
  let L := (Z.filter α β τ σ).live
  have sub : L ⊆ half W t false ∪ half W t true := by
    rw [← halves_union (by decide : false≠true)]
    exact Z.sub α β τ σ
  have col (i : Bool) :
      (box D D (half W t i) H G u v).filter α β τ σ =
        Packet.mk D (L ∩ half W t i) (p^u*q^v) := by
    exact congrArg (fun S => Packet.mk D S (p^u*q^v))
      (restrict_cols D W (half W t i) (filter_subset _ _) u v H G)
  have row (i : Bool) :
      (box D (half D r i) W H G u v).filter α β τ σ =
        Packet.mk (half D r i) L (p^u*q^v) := by
    exact congrArg (fun S => Packet.mk (half D r i) S (p^u*q^v))
      (restrict_rows same fp fq (gate.rows i).nr (filter_subset _ _) u v)
  dsimp only
  have mm (x y : Box N a b) :
      Multiset.map (Box.filter α β τ σ) ({x,y} : Multiset _) =
      {x.filter α β τ σ, y.filter α β τ σ} := by
    change Multiset.map _ (_ ::ₘ _) = _
    rw [Multiset.map_cons, Multiset.map_singleton]
    rfl
  simp only [onCols,onRows,mm,col,row]
  have ne : false ≠ true := by decide
  exact ⟨Run.split (gate.cols false) (gate.cols true) (halves_disjoint ne)
      (halves_union ne) (halves_disjoint ne) sub,
    Run.restore (gate.cols false) (gate.cols true) (halves_disjoint ne)
      (halves_union ne) (halves_disjoint ne) sub⟩

end OrderFour.History
