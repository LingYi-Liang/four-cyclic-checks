import OrderFour.DetectSign
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical

variable {X : Type} {p q : ℕ} {D : Finset X}
variable {r : X → Fin p} {s : X → Fin q} {l m : X → Bool}

theorem side_comm (S : Finset X) (l m : X → Bool) (a b : Bool) :
    side (side S l a) m b = side (side S m b) l a := by
  ext x
  simp only [side,mem_filter]
  tauto

theorem cross_bound (hp : 2<p) (hq : 4<q)
    (L : ∀ b, Balanced (side D l b) r)
    (H : ∀ b, Balanced (side D m b) s)
    (avoid : ∀ x ∈ D, ∀ y ∈ D, l x≠l y → m x≠m y → r x≠r y → s x=s y)
    (a b : Bool)
    (large : (side D l a).card < 3*(side (side D l a) m b).card) :
    5*(side (side D l (!a)) m (!b)).card ≤ 2*(side D m (!b)).card := by
  let U := side (side D l a) m b
  let V := side (side D l (!a)) m (!b)
  let S := side D m (!b)
  have hn : 0<U.card := by change (side D l a).card < 3*U.card at large;omega
  obtain ⟨x,hx⟩ := card_pos.mp hn
  have varying : ∃ z ∈ U, r x≠r z := by
    by_contra! fixed
    have bound := card_le_card (show U ⊆ (side D l a).filter (fun u => r u=r x) from
      fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(fixed z hz).symm⟩)
    have t := (L a).copies (r x)
    have d := Nat.mul_le_mul hp bound
    change (side D l a).card < 3*U.card at large
    omega
  obtain ⟨z,hz,ne⟩ := varying
  have related (u) (hu : u ∈ U) (v) (hv : v ∈ V) (sep : r u≠r v) : s v=s u := by
    obtain ⟨du,mu⟩ := mem_filter.mp hu
    obtain ⟨du,lu⟩ := mem_filter.mp du
    obtain ⟨dv,mv⟩ := mem_filter.mp hv
    obtain ⟨dv,lv⟩ := mem_filter.mp dv
    exact (avoid u du v dv (by simp [lu,lv]) (by simp [mu,mv]) sep).symm
  let f := fun i => S.filter (fun x => s x=i)
  have sub : V ⊆ f (s x) ∪ f (s z) := by
    intro v hv
    have mem : v ∈ S := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
    by_cases d : r x=r v
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem,related z hz v hv (d ▸ ne.symm)⟩))
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem,related x hx v hv d⟩))
  have bnd := (card_le_card sub).trans (card_union_le _ _)
  have d := Nat.mul_le_mul hq bnd
  rw [mul_add] at d
  have l1 : S.card=q*(f (s x)).card := (H (!b)).copies (s x)
  have l2 : S.card=q*(f (s z)).card := (H (!b)).copies (s z)
  change 5*V.card ≤ 2*S.card
  omega

/-- Two actual binary classifications, each uniform in its own digit,
admit a pair separated in both digits and in both classifications. -/
theorem crossed_classes (hp : 2<p) (hq : 4<q)
    (L : ∀ b, Balanced (side D l b) r)
    (H : ∀ b, Balanced (side D m b) s)
    (ln : ∀ b, (side D l b).Nonempty)
    (hn : ∀ b, (side D m b).Nonempty) :
    ∃ x ∈ D, ∃ y ∈ D, l x≠l y ∧ m x≠m y ∧ r x≠r y ∧ s x≠s y := by
  by_contra! avoid
  have f := cross_bound hp hq L H avoid
  have k (b) := split_card (side D l b) m
  have j (b) := split_card (side D m b) l
  simp only [side_comm D m l] at j
  have zero := card_pos.mpr (ln false)
  have one := card_pos.mpr (ln true)
  have two := card_pos.mpr (hn false)
  have three := card_pos.mpr (hn true)
  have u := k false
  have v := k true
  have w := j false
  have z := j true
  have a := f false false
  have b := f true false
  have c := f false true
  have d := f true true
  simp only [Bool.not_true,Bool.not_false] at a b c d
  omega

end OrderFour.Advance
