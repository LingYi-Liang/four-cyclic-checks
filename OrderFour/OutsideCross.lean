import OrderFour.CrossedClasses
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical

variable {X : Type} [DecidableEq X] {p q : ℕ} {U S : Finset X}
variable {r : X → Fin p} {s : X → Fin q}

/-- A nontrivial part uniform in the first digit and a parent
uniform in the second digit have a joint comparison across the part. -/
theorem outside_cross (hp : 2<p) (hq : 2<q) (inc : U ⊆ S)
    (b : Balanced U r) (h : Balanced S s) (un : U.Nonempty) (sn : (S \ U).Nonempty) :
    ∃ a ∈ U, ∃ z ∈ S \ U, r a≠r z ∧ s a≠s z := by
  by_contra! no
  obtain ⟨z,hz⟩ := sn
  have same (v) (hv : v ∈ S \ U) : s v=s z := by
    obtain ⟨x,hx,d,e⟩ := b.avoids un hp (r v) (r z)
    exact (no x hx v hv d).symm.trans (no x hx z hz e)
  let T := U.filter fun x => r x=r z
  let V := S.filter fun x => s x=s z
  have cover : S ⊆ T ∪ V := by
    intro x hx
    by_cases k : x ∈ U
    · by_cases d : r x=r z
      · exact mem_union_left _ (mem_filter.mpr ⟨k,d⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hx,no x k z hz d⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,same x (mem_sdiff.mpr ⟨hx,k⟩)⟩)
  have size := (card_le_card cover).trans (card_union_le _ _)
  have a : 3*T.card ≤ S.card := (Nat.mul_le_mul_right T.card hp).trans
    ((b.copies (r z)).ge.trans (card_le_card inc))
  have c : 3*V.card ≤ S.card := (Nat.mul_le_mul_right V.card hq).trans (h.copies (s z)).ge
  have := card_pos.mpr (un.mono inc)
  omega

theorem inter_leftover {V : Finset X}
    (half : S.card=2*U.card) (eq : U.card=V.card)
    (inBoth : (U ∩ V).Nonempty) : ((S \ U) \ (V \ U)).Nonempty := by
  have h := card_union_add_card_inter U V
  have pos := card_pos.mpr inBoth
  obtain ⟨x,hx,k⟩ := exists_mem_notMem_of_card_lt_card (show (U ∪ V).card < S.card by omega)
  exact ⟨x,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,fun u => k (mem_union_left _ u)⟩,
    fun v => k (mem_union_right _ (mem_sdiff.mp v).1)⟩⟩

end OrderFour.Advance
