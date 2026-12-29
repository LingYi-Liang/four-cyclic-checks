import OrderFour.FromFilters
import OrderFour.Hybrid

set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {A B : Finset (Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

abbrev Perms (p : ℕ) := Word p → Word p → Equiv.Perm (Fin p)

/-- An odd-digit test is keyed by the two opposing parents. -/
def Test (t : Perms p) (x y : Atoms.Stream p) (s : Finset (Fin a)) :=
  ∀ i ∈ s, t (prefixOf x i.val) (prefixOf y i.rev.val) (x i.val) = y i.rev.val

def forColumn (y : Atoms.Stream p) (r : Word p → Fin p) : Perms p :=
  fun x z => Equiv.swap (r x) (y z.length)

omit [NeZero p] in
theorem chosen_target {X : Type*} (s : X → Finset (Fin a)) (α : X → Atoms.Stream p)
    (x : X) (y : Atoms.Stream p) (r : Word p → Fin p) :
    Test (forColumn y r) (α x) y (s x) ↔ (finite α s).pass 0 x r := by
  have act (i : Fin a) : forColumn y r (prefixOf (α x) i.val) (prefixOf y i.rev.val)
      (α x i.val) = y i.rev.val ↔ r (prefixOf (α x) i.val) = α x i.val := by
    rw [forColumn,prefix_length]
    have hit := Equiv.swap_apply_left (r (prefixOf (α x) i.val)) (y i.rev.val)
    constructor
    · intro eq
      exact (Equiv.swap _ _).injective (hit.trans eq.symm)
    · intro eq
      exact (congrArg (Equiv.swap _ _) eq.symm).trans hit
  constructor
  · intro h j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
    exact (act i).mp (h i hi)
  · intro h i hi
    exact (act i).mpr (h _ (mem_filter.mpr ⟨mem_image_of_mem Fin.val hi,Nat.zero_le _⟩))

def lettersP (h : Primes p q) (x : Cyclic p q a b) := seq (h.coords a b x).1.2
def lettersQ (h : Primes p q) (x : Cyclic p q a b) := seq (h.coords a b x).2

def Live (h : Primes p q) (A B : Finset (Cyclic p q a b))
    (l : ↥A → ↥B → Finset (Fin a)) (r : ↥A → ↥B → Finset (Fin b))
    (t : Perms p) (s : Perms q) (x : Cyclic p q a b) :=
  if hx : x ∈ A then
    (univ.filter fun j : ↥B =>
      Test t (lettersP h x) (lettersP h j.val) (l ⟨x,hx⟩ j) ∧
      Test s (lettersQ h x) (lettersQ h j.val) (r ⟨x,hx⟩ j)).image Subtype.val
  else ∅

theorem Live.sub (h : Primes p q) (t : Perms p) (s : Perms q)
    (x : Cyclic p q a b) (hx : x ∈ A) : Live h A B l r t s x ⊆ B := by
  intro y hy
  rw [Live,dif_pos hx] at hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact j.property

theorem Live.test (h : Primes p q) (t : Perms p) (s : Perms q) (x : ↥A) (j : ↥B) :
    j.val ∈ Live h A B l r t s x.val ↔
    Test t (lettersP h x.val) (lettersP h j.val) (l x j) ∧
    Test s (lettersQ h x.val) (lettersQ h j.val) (r x j) := by
  rw [Live,dif_pos x.property]
  constructor
  · intro hy
    obtain ⟨k,hk,eq⟩ := mem_image.mp hy
    obtain rfl := Subtype.ext eq
    exact (mem_filter.mp hk).2
  · intro hh
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩

theorem Live.pass (h : Primes p q) (t : Word p → Fin p) (s : Word q → Fin q)
    (j : ↥B) (x : ↥A) :
    j.val ∈ Live h A B l r (forColumn (lettersP h j.val) t) (forColumn (lettersQ h j.val) s) x.val ↔
    (PlanL h A (fun x => l x j)).pass 0 x t ∧ (PlanR h A (fun x => r x j)).pass 0 x s := by
  rw [Live.test]
  exact and_congr (chosen_target (fun x => l x j) (fun x => lettersP h x.val) x _ _)
    (chosen_target (fun x => r x j) (fun x => lettersQ h x.val) x _ _)

end OrderFour.Selections
