import OrderFour.Partitions
import OrderFour.Readout

/- A counting proof of the two-neighbour argument. Fix one common
column of the proposed half and partition that column. An odd half
has an odd intersection with one of the actual states. No summation
over squared overlaps is necessary. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Rect
open Finset
variable {N : ℕ} {A B C D W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {ι : Type*} [Fintype ι] {R T : ι → Finset (ZMod N)}

def UpToSign (F : ZMod N → ZMod N → ℂ) (E : Finset (ZMod N)) (u v : ZMod N) :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ E, F x u * star (F x v) = c ∨ F x u * star (F x v) = -c

theorem sign_even {u v} (sg : UpToSign F C u v) (zero : corr F C u v = 0) :
    2 ∣ C.card := by
  classical
  obtain ⟨c,nz,sign⟩ := sg
  let f := fun x => F x u * star (F x v)
  let X := C.filter fun x => f x = c
  let Y := C.filter fun x => ¬ f x = c
  have plus : ∑ x ∈ X, f x = (X.card:ℂ)*c := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ hx => (mem_filter.mp hx).2
  have minus : ∑ x ∈ Y, f x = (Y.card:ℂ)*(-c) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx =>
      (sign x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2
  have eq : (∑ x ∈ X, f x) + ∑ x ∈ Y, f x = 0 :=
    (sum_filter_add_sum_filter_not _ _ _).trans zero
  rw [plus,minus,mul_neg,← sub_eq_add_neg,sub_eq_zero] at eq
  have same : X.card = Y.card := Nat.cast_injective (R:=ℂ) (mul_right_cancel₀ nz eq)
  have size : X.card+Y.card = C.card :=
    card_filter_add_card_filter_not (s:=C) (fun x => f x = c)
  exact ⟨X.card,by omega⟩

omit [Fintype ι] in
theorem Partition.disjoint_on_column (p : Partition A B F R T) {u} {i j}
    (hu : u ∈ T i) (hv : u ∈ T j) (ne : i ≠ j) : Disjoint (R i) (R j) := by
  rw [disjoint_left]
  intro x hx hz
  exact ne ((p.cover _ ((p.sat i).rows hx) _ ((p.sat i).cols hu)).unique
    ⟨hx,hu⟩ ⟨hz,hv⟩)

omit [Fintype ι] in
theorem Partition.disjoint_on_row (p : Partition A B F R T) {x} {i j}
    (hx : x ∈ R i) (hz : x ∈ R j) (ne : i ≠ j) : Disjoint (T i) (T j) := by
  rw [disjoint_left]
  intro y hy hv
  exact disjoint_left.mp (p.disjoint_on_column hy hv ne) hx hz

theorem Partition.odd_overlap (p : Partition A B F R T) (ca : C ⊆ A)
    (odd : C.card%2=1) {u} (hu : u ∈ B) :
    ∃ i, u ∈ T i ∧ (C ∩ R i).card%2=1 := by
  classical
  let J := univ.filter fun i => u ∈ T i
  have eq : C.card = ∑ i ∈ J, (C ∩ R i).card := by
    have dis : Set.PairwiseDisjoint (↑J : Set ι) (fun i => C ∩ R i) := by
      intro i hi j hj ne
      exact (p.disjoint_on_column (mem_filter.mp hi).2 (mem_filter.mp hj).2 ne).mono
        inter_subset_right inter_subset_right
    rw [← card_biUnion dis]
    congr 1
    ext x
    simp only [mem_biUnion,mem_inter,J,mem_filter,mem_univ,true_and]
    constructor
    · intro hx
      obtain ⟨i,⟨h1,h2⟩,_⟩ := p.cover x (ca hx) u hu
      exact ⟨i,h2,hx,h1⟩
    · rintro ⟨_,_,hx,_⟩
      exact hx
  rw [eq] at odd
  obtain ⟨i,hi,h⟩ := Readout.oddClass J (fun i => (C ∩ R i).card) odd
  exact ⟨i,(mem_filter.mp hi).2,h⟩

theorem same_area (p : Saturated A B F C W) {E V} (q : Saturated A B F E V)
    (r : E ⊆ C) (s : V ⊆ W) : E=C ∧ V=W := by
  have le := card_le_card r
  have ls := card_le_card s
  have e := q.size.trans p.size.symm
  have cr : C.card ≤ E.card := by
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr p.nt)
    rw [← e]
    exact Nat.mul_le_mul_left _ ls
  have eq := eq_of_subset_of_card_le r cr
  subst E
  exact ⟨rfl,eq_of_subset_of_card_le s
    (Nat.mul_left_cancel (card_pos.mpr p.nr) e).symm.le⟩

/-- A.1 in terms of the two alternatives from the prefix depths.
At equal depths the rectangle is inside the parent and its column
label. At greater depth on some axis there is a whole neighbour
with proportional odd phases on the intersection. -/
theorem Partition.neighbour (p : Partition A B F R T) (f : Flat A B F) (i : ι)
    (half : Saturated A B F (D \ R i) (T i)) (odd : (D \ R i).card%2=1)
    (geometry : ∀ j, ∀ u ∈ T i, u ∈ T j → ((D \ R i) ∩ R j).Nonempty →
      (R j ⊆ D ∧ T j ⊆ T i) ∨
      ∃ k, R k = D ∧ k ≠ j ∧ ∃ v ∈ T k, UpToSign F (D ∩ R j) u v) :
    ∃ j, R j = D \ R i ∧ T j = T i := by
  obtain ⟨u,hu⟩ := half.nt
  obtain ⟨j,hj,hodd⟩ := p.odd_overlap half.rows odd (half.cols hu)
  have ne : ((D \ R i) ∩ R j).Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  obtain ⟨hd,hout⟩ := mem_sdiff.mp h1
  have diff : i ≠ j := by intro eq; exact hout (eq.symm ▸ h2)
  have dis := p.disjoint_on_column hu hj diff
  have eq : (D \ R i) ∩ R j = D ∩ R j := by
    ext z
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,fun h' => disjoint_left.mp dis h' h.2⟩,h.2⟩⟩
  rcases geometry j u hu hj ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hd,hout⟩,h2⟩⟩ with ⟨r,s⟩|⟨k,hk,d,v,hv,sg⟩
  · refine ⟨j,same_area half (p.sat j) ?_ s⟩
    intro z hz
    exact mem_sdiff.mpr ⟨r hz,fun h => disjoint_left.mp dis h hz⟩
  · have col := p.disjoint_on_row (show x ∈ R k from hk.symm ▸ hd) h2 d
    have z := (p.sat k).disjoint (p.sat j) f col hv hj
    rw [hk] at z
    have ev := sign_even sg z
    rw [eq] at hodd
    omega

end OrderFour.Rect
