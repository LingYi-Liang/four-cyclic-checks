import OrderFour.DigitOrder
import OrderFour.Families
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {S U V Z : Finset (Place N)}
variable [NeZero p] {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {i : Fin p}

theorem one_more (dv : p^a ∣ N) :
    Same p (j.val+1) x y ↔ Same p j.val x y ∧ digitsOf π x j.val=digitsOf π y j.val := by
  constructor
  · intro h
    have key := common_prefix π dv j.isLt h
    exact ⟨h.before (Nat.le_succ _),(List.cons.inj key).1⟩
  rintro ⟨h,d⟩
  apply same_from_digits π j.isLt
  exact congrArg₂ List.cons d (common_prefix π dv j.isLt.le h)

theorem Root.child (h : Root p q j.val s A D) (dv : p^a ∣ N) (i : Fin p) :
    Root p q (j.val+1) s A (part π D j i) := by
  refine ⟨(filter_subset _ _).trans h.sub,?_⟩
  intro x hx z hz
  obtain ⟨m,k⟩ := mem_filter.mp hx
  rw [part,mem_filter,h.full _ m _ hz,one_more (π:=π) dv,k]
  grind only

theorem part_of_root (h : Root p q j.val s A D) (dv : p^a ∣ N) (hx : x ∈ D) :
    part π D j (digitsOf π x j.val)=around p q (j.val+1) s A x := by
  apply (h.child (π:=π) dv _).unique (root_around _ _ _ _ _ _) (mem_filter.mpr ⟨hx,rfl⟩)
  exact mem_filter.mpr ⟨h.sub hx,by unfold Same;rw [sub_self];exact ⟨dvd_zero _,dvd_zero _⟩⟩

omit [NeZero N] [NeZero p] in
theorem Root.unique_containing (h : Root p q r s A D) (l : Root p q r s A W)
    (nr : R.Nonempty) (d : R ⊆ D) (w : R ⊆ W) : D=W := by
  obtain ⟨x,hx⟩ := nr
  exact h.unique l (d hx) (w hx)

omit [NeZero N] [NeZero p] in
theorem around_contains (sub : R ⊆ A) (hx : x ∈ R)
    (l : ∀ x ∈ R, ∀ y ∈ R, Same p r x y)
    (k : ∀ x ∈ R, ∀ y ∈ R, Same q s x y) : R ⊆ around p q r s A x :=
  fun _ hy => mem_filter.mpr ⟨sub hy,l _ hx _ hy,k _ hx _ hy⟩

theorem Root.whole_of_fixed (h : Root p q j.val s A D) (dv : p^a ∣ N)
    (sub : R ⊆ D) (fixed : ∀ x ∈ R, digitsOf π x j.val=i) :
    ∃ U, Root p q (j.val+1) s A U ∧ R ⊆ U ∧ U ⊆ D :=
  ⟨_,h.child (π:=π) dv i,fun _ hx => mem_filter.mpr ⟨sub hx,fixed _ hx⟩,filter_subset _ _⟩

omit [NeZero N] [NeZero p] in
theorem Root.parent (h : Root p q (r+1) s A D) (hx : x ∈ D) :
    ∃ U, Root p q r s A U ∧ D ⊆ U := by
  refine ⟨_,root_around A p q r s x,?_⟩
  exact around_contains h.sub hx
    (fun _ m _ n => (h.common m n).1.before (Nat.le_succ _)) (fun _ m _ n => (h.common m n).2)

theorem Root.shrink (h : Root p q (j.val+1) s A D) (dv : p^a ∣ N) (hx : x ∈ D)
    (π : ZMod N →+* ZMod (p^a)) : ∀ y ∈ D, digitsOf π y j.val=digitsOf π x j.val := by
  intro y hy
  exact ((one_more (π:=π) dv).mp (h.common hy hx).1).2

end OrderFour.Process
