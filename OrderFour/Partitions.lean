import OrderFour.Saturation

/- Conservation of the local wave identities and a uniform test
for advancing an entire family. All supports are actual finite sets. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Rect
open Finset
variable {N : ℕ} {A B R T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

structure Pairing (A B : Finset (ZMod N)) (F : ZMod N → ZMod N → ℂ) : Prop where
  row : Flat A B F
  col : Flat B A (fun y x => F x y)
  eq : A.card = B.card

theorem Pairing.reverse (f : Pairing A B F) : Pairing B A (fun y x => F x y) :=
  ⟨f.col,f.row,f.eq.symm⟩

theorem Pairing.character [NeZero N] (sp : Spectral A B) :
    Pairing A B (fun x y => ZMod.stdAddChar (x*y)) := by
  refine ⟨actual sp,?_,sp.2.1⟩
  have e : (fun y x : ZMod N => ZMod.stdAddChar (x*y)) =
      (fun y x => ZMod.stdAddChar (y*x)) := by
    funext y x;rw [mul_comm]
  rw [e]
  exact actual sp.symm

theorem Pairing.signed [NeZero N] {k : ℕ} (sp : Spectral A B) (eq : N=4*k) (e : Bool) :
    Pairing A B (twisted (shearPhase e)) :=
  ⟨deformed sp eq e,⟨(sp.shears eq e).2,fun y x => (deformed sp eq e).unit x y⟩,sp.2.1⟩

theorem RankOne.reverse (r : RankOne F R T) : RankOne (fun y x => F x y) T R :=
  fun y hy w hw x hx z hz => (r x hx z hz y hy w hw).trans (mul_comm _ _)

theorem Saturated.reverse (s : Saturated A B F R T) (f : Pairing A B F) :
    Saturated B A (fun y x => F x y) T R :=
  ⟨s.cols,s.rows,s.nt,s.nr,s.rank.reverse,(Nat.mul_comm _ _).trans (s.size.trans f.eq.symm)⟩

theorem Saturated.restrict_sum (s : Saturated A B F R T) (f : Pairing A B F)
    {x z y} (hx : x ∈ R) (hz : z ∈ A) (hy : y ∈ T) :
    (∑ w ∈ T, F x w * star (F z w)) =
    if z ∈ R then (T.card:ℂ) * (F x y * star (F z y)) else 0 := by
  split
  next h =>
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun w hw => proportional f.col s.rank.reverse hw hy hx h
  next h =>
    have t := (s.reverse f).outside f.col hx hz h
    rw [← star_zero (R:=ℂ),← t]
    unfold corr
    rw [star_sum]
    exact sum_congr rfl fun w _ => by rw [star_mul,star_star]

variable {ι : Type*} [Fintype ι]

structure Partition (A B : Finset (ZMod N)) (F : ZMod N → ZMod N → ℂ)
    (R T : ι → Finset (ZMod N)) : Prop where
  sat : ∀ i, Saturated A B F (R i) (T i)
  cover : ∀ x ∈ A, ∀ y ∈ B, ∃! i, x ∈ R i ∧ y ∈ T i

theorem start [NeZero N] (sp : Spectral A B) (F : ZMod N → ZMod N → ℂ) :
    Partition A B F (fun _ : ↥B => A) (fun i => {i.val}) := by
  constructor
  · intro i
    refine ⟨Subset.rfl,singleton_subset_iff.mpr i.property,sp.1,singleton_nonempty _,
      ?_,by simp [sp.2.1]⟩
    intro x _ z _ y hy w hw
    rw [mem_singleton.mp hy,mem_singleton.mp hw]
  · intro x hx y hy
    exact ⟨⟨y,hy⟩,⟨hx,mem_singleton_self _⟩,fun j hj => Subtype.ext (mem_singleton.mp hj.2).symm⟩

theorem Partition.identity {R T : ι → Finset (ZMod N)}
    (p : Partition A B F R T) (f : Pairing A B F)
    (rep : ι → ZMod N) (hr : ∀ i, rep i ∈ T i)
    {x z} (hx : x ∈ A) (hz : z ∈ A) :
    (∑ i, if x ∈ R i ∧ z ∈ R i then
      ((T i).card:ℂ) * (F x (rep i) * star (F z (rep i))) else 0) =
      if x=z then (B.card:ℂ) else 0 := by
  classical
  let J := univ.filter fun i => x ∈ R i
  let w := fun y => F x y * star (F z y)
  have part : ∑ y ∈ B, w y = ∑ i ∈ J, ∑ y ∈ T i, w y := by
    calc
      _ = ∑ y ∈ B, ∑ i ∈ J, if y ∈ T i then w y else 0 := by
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨i,⟨ri,ti⟩,u⟩ := p.cover x hx y hy
        rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,ri⟩),if_pos ti]
        intro j hj ne
        exact if_neg fun ht => ne (u j ⟨(mem_filter.mp hj).2,ht⟩)
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_ite_mem,inter_eq_right.mpr (p.sat i).cols]
  rw [← f.row.gram x hx z hz,part]
  unfold J
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : x ∈ R i
  · rw [if_pos hi]
    simp only [hi,true_and]
    exact ((p.sat i).restrict_sum f hi hz (hr i)).symm
  · simp [hi]

/-- Once supports of an allowed switch are rank one, no separate
saturation hypothesis on its outputs is needed. -/
theorem advance (f : Flat A B F) (R T : ι → Finset (ZMod N))
    (rows : ∀ i, R i ⊆ A) (cols : ∀ i, T i ⊆ B)
    (rank : ∀ i, RankOne F (R i) (T i))
    (cover : ∑ i, (R i).card * (T i).card = Fintype.card ι * B.card)
    (ne : B.Nonempty) : ∀ i, Saturated A B F (R i) (T i) := by
  have s : (∑ i, (R i).card * (T i).card) = ∑ _i : ι, B.card := by
    simpa [nsmul_eq_mul] using cover
  have h := (sum_eq_sum_iff_of_le
    (fun i _ => bound f (rows i) (cols i) (rank i))).mp s
  intro i
  have eq := h i (mem_univ _)
  have pos : 0 < (R i).card * (T i).card := eq.symm ▸ card_pos.mpr ne
  exact ⟨rows i,cols i,card_pos.mp (Nat.pos_of_mul_pos_right pos),
    card_pos.mp (Nat.pos_of_mul_pos_left pos),rank i,eq⟩

end OrderFour.Rect
