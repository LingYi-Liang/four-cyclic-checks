import OrderFour.Arrival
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


def invTests (τ : Perms p) : Perms p := fun i j => (τ j i).symm

theorem inv_inv (τ : Perms p) : invTests (invTests τ)=τ := rfl

omit [NeZero N] in
theorem line_reverse (α : ZMod N → Atoms.Stream p) (τ : Perms p)
    (x y : ZMod N) (s : Finset (Fin a)) :
    lineTest α (invTests τ) y x s ↔ Test τ (α x) (α y) s := by
  unfold lineTest Test invTests
  exact forall_congr' fun _ => forall_congr' fun _ => by rw [Equiv.symm_apply_eq,eq_comm]

omit [NeZero N] in
theorem test_both (α : ZMod N → Atoms.Stream p) (τ : Perms p)
    (x y : ZMod N) {s u v : Finset (Fin a)} (hs : s=OrderFour.Pure.flip u ∪ v) :
    Test τ (α x) (α y) s ↔ lineTest α τ x y u ∧ lineTest α (invTests τ) y x v := by
  rw [hs,line_reverse,← read_flip α τ x y (OrderFour.Pure.flip u ∪ v)]
  have eq : OrderFour.Pure.flip (OrderFour.Pure.flip u ∪ v) = u ∪ OrderFour.Pure.flip v := by
    ext i
    simp only [OrderFour.Pure.mem_flip,mem_union,Fin.rev_rev]
  rw [eq,← read_flip]
  simp only [lineTest,mem_union,or_imp,forall_and]

/-- For a fixed opposing point every permutation system induces a
single assignment of targets to the parents in this tree. -/
def asTarget [NeZero p] (τ : Perms p) (y : Atoms.Stream p) (a : ℕ) : Word p → Fin p :=
  fun w => τ (prefixOf y (a-(w.length+1))) w (y (a-(w.length+1)))

omit [NeZero N] in
theorem asTarget_iff [NeZero p] (α : ZMod N → Atoms.Stream p)
    (τ : Perms p) (L : ZMod N → Finset (Fin a)) (x y : ZMod N) :
    lineTest α τ x y (L y) ↔
      (Selections.finite α L).pass 0 y (asTarget τ (α x) a) := by
  have key (i : Fin a) :
      asTarget τ (α x) a (prefixOf (α y) i.val) =
      τ (prefixOf (α x) i.rev.val) (prefixOf (α y) i.val) (α x i.rev.val) := by
    simp only [asTarget,prefix_length,Fin.val_rev]
  constructor
  · intro h j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
    change asTarget τ (α x) a (prefixOf (α y) i.val) = α y i.val
    rw [key]
    exact h i hi
  · intro h i hi
    rw [← key]
    exact h _ (mem_filter.mpr ⟨mem_image_of_mem Fin.val hi,Nat.zero_le _⟩)

def matched (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    (τ : Perms p) (σ : Perms q) (H : ZMod N → ZMod N → Finset (Fin a))
    (G : ZMod N → ZMod N → Finset (Fin b)) (x y : ZMod N) :=
    lineTest α τ x y (H x y) ∧ lineTest β σ x y (G x y)

omit [NeZero N] in
theorem move_row (common : Common D W H G) (fp : Frozen α D W H) (fq : Frozen β D W G)
    {x z y} (hx : x ∈ D) (hz : z ∈ D) (hy : y ∈ W)
    (m : matched α β τ σ H G x y) : matched α β τ σ H G z y := by
  have pair := common x hx z hz y hy
  exact ⟨fp.move hx hz hy pair.1 m.1,fq.move hx hz hy pair.2 m.2⟩

omit [NeZero N] in
theorem unique_match [NeZero p] [NeZero q] (τ : Perms p) (σ : Perms q) (x : ZMod N)
    (good : Exact (Selections.finite α (H x)) (Selections.finite β (G x)) W 0 0) :
    ∃! y, y ∈ W ∧ matched α β τ σ H G x y := by
  simp only [matched,asTarget_iff]
  exact good _ _

end OrderFour.History
