import OrderFour.VisibleHalf
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}


variable (t : Interior M A B D e P Q f π ρ j k)






variable {t}

variable [Fintype ι] {u : Fin p} {s : Fin q} (c : Corners t i u s)




omit [Fintype ι] [NeZero p] [NeZero q] [NeZero N] in
theorem sign_sum_bound (R : Finset (ZMod N)) (v : ZMod N → ℤ)
    (signs : ∀ x, v x=1 ∨ v x= -1) :
    |∑ x ∈ R, v x|≤(R.card:ℤ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (x) : |v x|=1 := by rcases signs x with t|t <;> simp [t]
  simp [h]

omit [Fintype ι] [NeZero p] [NeZero q] [NeZero N] in
/-- A set of constant sign and constant digit cannot have half
the mass or more in an odd population with equal signed counts.
Compare its own digit to any one different digit. -/
theorem minority {S : Finset (ZMod N)} {l : ℕ} (hp : 1<l)
    (d : ZMod N → Fin l) (v : ZMod N → ℤ) (signs : ∀ x, v x=1 ∨ v x= -1)
    (odd : R.card%2=1) (all : EqualCounts R d v)
    (sub : S ⊆ R) (letter : ∀ y ∈ S, d y=d x) (same : ∀ y ∈ S, v y=v x) :
    2*S.card<R.card := by
  have : Nontrivial (Fin l) := Fin.nontrivial_iff_two_le.mpr hp
  obtain ⟨j,ne⟩ := exists_ne (d x)
  let U := R.filter fun a => d a=d x
  let V := R.filter fun a => d a=j
  have le : S ⊆ U := fun y hy => mem_filter.mpr ⟨sub hy,letter _ hy⟩
  have h : Disjoint U V := disjoint_left.mpr fun _ u v =>
    ne ((mem_filter.mp v).2.symm.trans (mem_filter.mp u).2)
  have area := card_le_card (show U ∪ V ⊆ R from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint h] at area
  have m : (∑ a ∈ S, v a)=(S.card:ℤ)*v x := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl same
  have eq := sum_sdiff (f:=v) le
  have val : (∑ a ∈ U, v a)=∑ a ∈ V, v a := all _ _
  rw [val,m] at eq
  have a := sign_sum_bound (U \ S) v signs
  have b := sign_sum_bound V v signs
  rw [card_sdiff_of_subset le,abs_eq_max_neg] at a
  rw [abs_eq_max_neg] at b
  have le' := card_le_card le
  rcases signs x with h|h <;> rw [h] at eq <;> simp only [mul_one,mul_neg_one] at eq <;> omega

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem majority_moves {l : ℕ} (hp : 1<l)
    (t : Interior M A B D e P Q f π ρ j k) (d : ZMod N → Fin l)
    (odd : R.card%2=1)
    (law : EqualCounts R d (fun a => colourSign M e a y * colourSign M e a w))
    (large : R.card≤2*(patch t.eq R (colour t.eq x)).card) :
    ∃ z ∈ patch t.eq R (colour t.eq x), d z≠d x := by
  by_contra! no
  apply large.not_gt
  apply minority hp d _ _ odd law (filter_subset _ _) no
  · intro a ha
    have eq := (mem_filter.mp ha).2
    rw [same_sign t.eq e eq,same_sign t.eq e eq]
  · intro a
    unfold colourSign
    split_ifs <;> norm_num

end OrderFour.Advance
