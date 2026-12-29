import OrderFour.Branches
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {N p q a b : ℕ} {B : Finset (ZMod N)}

variable [NeZero p]

theorem earlier (hp : p.Prime) {S : Finset (Fin a)} (sub : S ⊆ positions p a B)
    (i n : ℕ) (before : ∀ j ∈ S, j.val < i) :
    p^S.card*(bucket p B i n).card ≤ B.card := by
  induction S using Finset.induction_on_max generalizing i with
  | empty =>
    rw [card_empty,pow_zero,one_mul]
    exact card_le_card (filter_subset _ _)
  | insert j s lt ih =>
    have ne : j ∉ s := fun m => (lt j m).false
    have old := ih (fun _ h => sub (mem_insert_of_mem h)) j.val
      (fun k hk => lt k hk)
    have le := before j (mem_insert_self _ _)
    have sm := card_le_card (deeper p B (show j.val+1 ≤ i from le) (Nat.ModEq.refl n))
    rw [card_insert_of_notMem ne,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left p sm).trans
      (grow hp (sub (mem_insert_self _ _)) n))).trans old

theorem later (hp : p.Prime) {S : Finset (Fin a)} (sub : S ⊆ positions p a B)
    (i n : ℕ) (after : ∀ j ∈ S, i≤j.val) (ne : (bucket p B i n).Nonempty) :
    p^S.card ≤ (bucket p B i n).card := by
  induction S using Finset.induction_on_min generalizing i n with
  | empty =>
    rw [card_empty,pow_zero];exact card_pos.mpr ne
  | insert j s lt ih =>
    have out : j ∉ s := fun m => (lt j m).false
    obtain ⟨x,hx⟩ := ne
    obtain ⟨mem,rel⟩ := mem_filter.mp hx
    have nx : (bucket p B (j.val+1) x.val).Nonempty :=
      ⟨x,mem_filter.mpr ⟨mem,Nat.ModEq.refl _⟩⟩
    have old := ih (fun _ h => sub (mem_insert_of_mem h)) (j.val+1) x.val
      (fun k hk => lt k hk) nx
    rw [card_insert_of_notMem out,pow_succ']
    exact ((Nat.mul_le_mul_left p old).trans (grow hp (sub (mem_insert_self _ _)) _)).trans
      (card_le_card (deeper p B (after j (mem_insert_self _ _)) rel))

/-- One parent has representatives in all p residue classes at this level. -/
def Full (p : ℕ) (B : Finset (ZMod N)) (i : ℕ) :=
  ∃ y : Fin p → ZMod N, (∀ k, y k ∈ B) ∧
    (∀ k l, (y k).val ≡ (y l).val [MOD p^i]) ∧
    ∀ k l, (y k).val ≡ (y l).val [MOD p^(i+1)] → k=l

theorem Full.forced (hp : p.Prime) {j : Fin a} (full : Full p B j.val)
    (small : B.card < p^(positions p a B).card * p) : j ∈ positions p a B := by
  by_contra no
  let S := positions p a B
  let H := S.filter fun i => i.val < j.val
  let T := S.filter fun i => ¬ i.val < j.val
  have count : H.card+T.card=S.card := card_filter_add_card_filter_not _
  obtain ⟨y,mem,incl,sep⟩ := full
  have child (k) : p^T.card ≤ (bucket p B (j.val+1) (y k).val).card := by
    refine later hp (filter_subset _ _) _ _ ?_ ⟨y k,mem_filter.mpr ⟨mem k,Nat.ModEq.refl _⟩⟩
    intro i hi
    obtain ⟨m,n⟩ := mem_filter.mp hi
    have ne : i.val ≠ j.val := fun t => no (Fin.ext t ▸ m)
    omega
  have lower := sum_children p B (fun k => (y k).val) (fun k => incl k 0) sep child
  have upper := earlier hp (S:=H) (B:=B) (filter_subset _ _) j.val (y 0).val
    (fun k hk => (mem_filter.mp hk).2)
  apply small.not_ge
  change p^S.card*p ≤ B.card
  rw [← count,pow_add,mul_assoc,mul_comm (p^T.card)]
  exact (Nat.mul_le_mul_left _ lower).trans upper

end OrderFour.Small
