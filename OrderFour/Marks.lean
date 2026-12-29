import OrderFour.GeneralSize
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}


/-- Marks are stored at row positions, starting with the least
significant digit. A reverse reading reflects the physical positions. -/
abbrev Marks (N a : ℕ) := ZMod N → ZMod N → Finset (Fin a)

def backward {a : ℕ} (H : Marks N a) : Marks N a :=
  fun y x => OrderFour.Pure.flip (H x y)

def SameBelow (H K : Marks N a) (r : ℕ) (R T : Finset (ZMod N)) :=
  ∀ x ∈ R, ∀ y ∈ T, ∀ j : Fin a, j.val<r → (j ∈ H x y ↔ j ∈ K x y)

def Signal (H : Marks N a) (r : ℕ) (w : Bool) (R T : Finset (ZMod N)) :=
  ∀ x ∈ R, ∀ y ∈ T, ∀ j : Fin a, j.val=r → (j ∈ H x y ↔ w=true)

def Agree (H : Marks N a) (G : Marks N b) (H' : Marks N a) (G' : Marks N b)
    (S : Finset (Place N)) :=
  ∀ j ∈ S, SameBelow H H' j.row.l j.row.pts j.col.pts ∧
    SameBelow G G' j.row.r j.row.pts j.col.pts

variable {r s : ℕ} {H H' : Marks N a} {G G' : Marks N b} {m : Bool}

omit [NeZero N]

theorem Signal.transfer (h : Signal H r m R T) (k : SameBelow H H' (r+1) R T) :
    Signal H' r m R T :=
  fun x hx y hy i hi => (k x hx y hy i (by omega)).symm.trans (h x hx y hy i hi)

theorem Signal.reverse (h : Signal H r m R T) (depth : r+s+1=a) :
    Signal (backward H) s m T R := by
  intro y hy x hx i e
  rw [backward,OrderFour.Pure.mem_flip]
  exact h _ hx _ hy _ (by rw [Fin.val_rev];omega)

theorem same_below_refl (H : Marks N a) (r : ℕ) (R T : Finset (ZMod N)) :
    SameBelow H H r R T := fun _ _ _ _ _ _ => Iff.rfl

theorem agree_refl (H : Marks N a) (G : Marks N b) (S : Finset (Place N)) :
    Agree H G H G S := fun _ _ => ⟨same_below_refl _ _ _ _,same_below_refl _ _ _ _⟩

def setMark (H : Marks N a) (r : ℕ) (m : Bool) (R T : Finset (ZMod N)) : Marks N a :=
  fun x y => univ.filter (fun j =>
    if x ∈ R ∧ y ∈ T ∧ j.val=r then m=true else j ∈ H x y)

theorem set_signal (H : Marks N a) (r : ℕ) (m : Bool) (R T : Finset (ZMod N)) :
    Signal (setMark H r m R T) r m R T := by
  intro x hx y hy i hi
  simp [setMark,hx,hy,hi]

theorem set_below (H : Marks N a) (r : ℕ) (m : Bool) (R T : Finset (ZMod N)) :
    SameBelow H (setMark H r m R T) r R T := by
  intro x hx y hy i hi
  simp [setMark,hx,hy,hi.ne]

end OrderFour.Process
