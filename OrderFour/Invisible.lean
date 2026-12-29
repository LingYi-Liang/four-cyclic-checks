import OrderFour.WidePosition
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N p q : ℕ} {R : Finset (ZMod N)}
variable {d : ZMod N → Fin p} {s : ZMod N → Fin q} {v : ZMod N → ℤ}

/-- If a nonconstant binary weight is invisible on separated
pairs, and the second coordinate is uniform, all points outside
one second-coordinate letter have a common first digit and weight. -/
theorem invisible (hq : 2<q) (bal : Balanced R s) (move : ∃ a ∈ R, ∃ b ∈ R, d a≠d b)
    (vary : ∃ a ∈ R, ∃ b ∈ R, v a≠v b)
    (blind : ∀ x ∈ R, ∀ y ∈ R, d x≠d y → s x≠s y → v x=v y) :
    ∃ u, ∃ b ∈ R, ∀ w ∈ R, s w≠u → d w=d b ∧ v w=v b := by
  obtain ⟨a,ha,b,hb,ab⟩ := move
  obtain ⟨l,hl,r,hr,lr⟩ := vary
  obtain ⟨x,hx,z,hz,ne,diff⟩ := cross_pair d v a b l r ha hb hl hr ab lr
  have equal : s x=s z := by
    by_contra n
    exact diff (blind x hx z hz ne n)
  have option (y) (hy : y ∈ R) (h : s y≠s x) :
      (d y=d x ∧ v y=v z) ∨ (d y=d z ∧ v y=v x) := by
    by_cases dx : d y=d x
    · exact Or.inl ⟨dx,blind y hy z hz (fun e => ne (dx.symm.trans e))
        (fun e => h (e.trans equal.symm))⟩
    have vy := blind y hy x hx dx h
    by_cases dz : d y=d z
    · exact Or.inr ⟨dz,vy⟩
    exact (diff (vy.symm.trans (blind y hy z hz dz (fun e => h (e.trans equal.symm))))).elim
  have same (y) (hy : y ∈ R) (cy : s y≠s x) (w) (hw : w ∈ R) (cw : s w≠s x)
      (yw : s y≠s w) : d y=d w ∧ v y=v w := by
    have f := blind y hy w hw
    rcases option y hy cy with h|h <;> rcases option w hw cw with k|k <;> grind
  obtain ⟨t,ht,tx,_⟩ := bal.avoids ⟨x,hx⟩ hq (s x) (s x)
  refine ⟨s x,t,ht,fun w hw cw => ?_⟩
  by_cases eq : s w=s t
  · obtain ⟨i,hi,ix,it⟩ := bal.avoids ⟨x,hx⟩ hq (s x) (s t)
    obtain ⟨l,r⟩ := same w hw cw i hi ix (by rw [eq];exact it.symm)
    have g := same i hi ix t ht tx it
    exact ⟨l.trans g.1,r.trans g.2⟩
  exact same w hw cw t ht tx eq

theorem detect_uniform (hp : 1<p) (hq : 2<q) (bal : Balanced R s)
    (move : ∃ a ∈ R, ∃ b ∈ R, d a≠d b)
    (signs : ∀ x, v x=1 ∨ v x= -1)
    (signed : EqualCounts R d v)
    (vary : ∃ a ∈ R, ∃ b ∈ R, v a≠v b) :
    ∃ x ∈ R, ∃ y ∈ R, d x≠d y ∧ s x≠s y ∧ v x≠v y := by
  by_contra! fail
  obtain ⟨u,b,hb,h⟩ := invisible hq bal move vary fail
  let S := R.filter fun x => s x ≠ u
  let U := R.filter fun x => s x = u
  have big : 2*S.card>R.card := by
    have e : U.card+S.card=R.card := card_filter_add_card_filter_not _
    have t : 3*U.card≤R.card := le_trans (Nat.mul_le_mul_right _ hq) (bal.copies u).ge
    have pos := card_pos.mpr (show R.Nonempty from ⟨b,hb⟩)
    omega
  have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  obtain ⟨l,ne⟩ := exists_ne (d b)
  let L := R.filter fun x => d x=d b
  let W := R.filter fun x => d x=l
  have sub : S ⊆ L := fun w hw => mem_filter.mpr
    ⟨(mem_filter.mp hw).1,(h _ (mem_filter.mp hw).1 (mem_filter.mp hw).2).1⟩
  have cc := sign_sum_bound (L \ S) v signs
  have ww := sign_sum_bound W v signs
  have add : (L \ S).card+W.card+S.card≤R.card := by
    have dj : Disjoint L W := disjoint_left.mpr fun _ a b =>
      ne ((mem_filter.mp b).2.symm.trans (mem_filter.mp a).2)
    have n := card_le_card (show L ∪ W ⊆ R from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dj] at n
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  have sm : (∑ a ∈ S, v a)=(S.card:ℤ)*v b := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ ha => (h _ (mem_filter.mp ha).1 (mem_filter.mp ha).2).2
  have eq := sum_sdiff (f:=v) sub
  have base : (∑ y ∈ L, v y)=∑ y ∈ W, v y := signed _ _
  rw [base,sm] at eq
  rw [abs_eq_max_neg] at cc ww
  rcases signs b with h|h <;> rw [h] at eq <;> simp only [mul_one,mul_neg_one] at eq <;> omega

end OrderFour.Advance
