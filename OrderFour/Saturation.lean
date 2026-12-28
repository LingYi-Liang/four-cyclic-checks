import OrderFour.Deformation

/- Unnormalised saturated rectangles. The support and cancellation
statements follow from the row Gram equation. They are consequences,
not fields of the saturation predicate. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Rect
open Finset
variable {N : ℕ} {A B R S T W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

structure Flat (A B : Finset (ZMod N)) (F : ZMod N → ZMod N → ℂ) : Prop where
  gram : GramRows A B F
  unit : ∀ x y, F x y * star (F x y) = 1

def RankOne (F : ZMod N → ZMod N → ℂ) (R T : Finset (ZMod N)) : Prop :=
  ∀ x ∈ R, ∀ z ∈ R, ∀ y ∈ T, ∀ w ∈ T, F x y * F z w = F x w * F z y

structure Saturated (A B : Finset (ZMod N)) (F : ZMod N → ZMod N → ℂ)
    (R T : Finset (ZMod N)) : Prop where
  rows : R ⊆ A
  cols : T ⊆ B
  nr : R.Nonempty
  nt : T.Nonempty
  rank : RankOne F R T
  size : R.card * T.card = B.card

def corr (F : ZMod N → ZMod N → ℂ) (R : Finset (ZMod N)) (y z : ZMod N) : ℂ :=
  ∑ x ∈ R, F x y * star (F x z)

theorem character_unit [NeZero N] (x : ZMod N) :
    ZMod.stdAddChar x * star (ZMod.stdAddChar x) = 1 := by
  rw [star_char,← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]

theorem actual [NeZero N] (sp : Spectral A B) :
    Flat A B (fun x y => ZMod.stdAddChar (x*y)) := by
  refine ⟨?_,fun _ _ => character_unit _⟩
  intro x hx z hz
  have f (y) : ZMod.stdAddChar (x*y) * star (ZMod.stdAddChar (z*y)) =
      ZMod.stdAddChar (y*(x-z)) := by
    rw [star_char,← AddChar.map_add_eq_mul,mul_sub,sub_eq_add_neg,mul_comm x,mul_comm z]
  simp_rw [f]
  split
  next he => simp [he,AddChar.map_zero_eq_one]
  next he => exact sp.symm.2.2 x hx z hz he

theorem deformed [NeZero N] {k : ℕ} (sp : Spectral A B) (eq : N=4*k) (e : Bool) :
    Flat A B (twisted (shearPhase e)) := by
  refine ⟨(sp.shears eq e).1,fun x y => ?_⟩
  unfold twisted
  rw [star_mul,mul_comm (star _),mul_mul_mul_comm,character_unit,phase_unit,one_mul]

theorem Flat.normSq (f : Flat A B F) (x y : ZMod N) :
    Complex.normSq (F x y) = 1 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj,Complex.ofReal_one]
  exact f.unit _ _

theorem Flat.pairing (f : Flat A B F) (r : R ⊆ A) (s : S ⊆ A) (u v : ZMod N) :
    (∑ y ∈ B, corr F R y u * star (corr F S y v)) =
      B.card * corr F (R ∩ S) v u := by
  unfold corr
  simp only [star_sum,star_mul,star_star,sum_mul_sum]
  rw [sum_comm,← filter_mem_eq_inter,mul_sum,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  have edge (z : ZMod N) (hz : z ∈ S) :
      (∑ y ∈ B, F x y * star (F x u) * (F z v * star (F z y))) =
        if x=z then (B.card:ℂ) * (F z v * star (F x u)) else 0 := by
    calc
      _ = (∑ y ∈ B, F x y * star (F z y)) * (F z v * star (F x u)) := by
        rw [sum_mul]
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [f.gram _ (r hx) _ (s hz),ite_mul,zero_mul]
  rw [sum_congr rfl edge,sum_ite_eq]

theorem Flat.energy (f : Flat A B F) (r : R ⊆ A) (u : ZMod N) :
    (∑ y ∈ B, Complex.normSq (corr F R y u)) = (B.card:ℝ)*R.card := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,← Complex.mul_conj,
    starRingEnd_apply]
  rw [f.pairing r r,inter_self]
  simp only [corr,f.unit,sum_const,nsmul_eq_mul,mul_one]

theorem proportional (f : Flat A B F) (h : RankOne F R T)
    {x z y w} (hx : x ∈ R) (hz : z ∈ R) (hy : y ∈ T) (hw : w ∈ T) :
    F x y * star (F x w) = F z y * star (F z w) := by
  calc
    _ = (F x y * F z w) * star (F x w) * star (F z w) := by
      rw [show (F x y * F z w) * star (F x w) * star (F z w) =
        F x y * star (F x w) * (F z w * star (F z w)) by ring,f.unit,mul_one]
    _ = _ := by rw [h x hx z hz y hy w hw,mul_comm (F x w),mul_assoc (F z y),
      f.unit,mul_one]

theorem inside (f : Flat A B F) (h : RankOne F R T) (nr : R.Nonempty)
    {w} (hw : w ∈ T) :
    (∑ y ∈ T, Complex.normSq (corr F R y w)) = (T.card:ℝ) * ((R.card:ℝ)*R.card) := by
  obtain ⟨z,hz⟩ := nr
  have test (y) (hy : y ∈ T) : Complex.normSq (corr F R y w) = R.card * (R.card:ℝ) := by
    have same : corr F R y w = ∑ _x ∈ R, (F z y * star (F z w)) :=
      sum_congr rfl fun _ hx => proportional f h hx hz hy hw
    rw [same,sum_const,nsmul_eq_mul,Complex.normSq_mul,Complex.normSq_mul,f.normSq,
      Complex.normSq_eq_norm_sq (star (F z w)),norm_star,Complex.sq_norm,f.normSq,one_mul,mul_one,
      ← Complex.ofReal_natCast,Complex.normSq_ofReal]
  rw [sum_congr rfl test,sum_const,nsmul_eq_mul]

theorem bound (f : Flat A B F) (r : R ⊆ A) (t : T ⊆ B) (h : RankOne F R T) :
    R.card*T.card ≤ B.card := by
  by_cases nr : R.Nonempty
  · by_cases nt : T.Nonempty
    · obtain ⟨u,hu⟩ := nt
      have le := sum_le_sum_of_subset_of_nonneg (f:=fun y => Complex.normSq (corr F R y u)) t
        (fun _ _ _ => Complex.normSq_nonneg _)
      rw [inside f h nr hu,f.energy r,← mul_assoc,mul_comm (T.card:ℝ) (R.card:ℝ)] at le
      have pos : (0:ℝ) < R.card := by exact_mod_cast card_pos.mpr nr
      exact_mod_cast (le_of_mul_le_mul_right le pos)
    · simp [not_nonempty_iff_eq_empty.mp nt]
  · simp [not_nonempty_iff_eq_empty.mp nr]

theorem Saturated.outside (h : Saturated A B F R T) (f : Flat A B F)
    {u y} (hu : u ∈ T) (hy : y ∈ B) (nt : y ∉ T) : corr F R y u = 0 := by
  have zero := sum_sdiff_eq_sub (f:=fun z => Complex.normSq (corr F R z u)) h.cols
  rw [f.energy h.rows,inside f h.rank h.nr hu,← h.size,Nat.cast_mul,
    show (R.card:ℝ)*T.card*R.card = T.card*((R.card:ℝ)*R.card) by ring,sub_self] at zero
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp zero y
      (mem_sdiff.mpr ⟨hy,nt⟩))

theorem Saturated.disjoint (h : Saturated A B F R T) (g : Saturated A B F S W)
    (f : Flat A B F) (sep : Disjoint T W) {u v} (hu : u ∈ T) (hv : v ∈ W) :
    corr F (R ∩ S) v u = 0 := by
  have zero : (∑ y ∈ B, corr F R y u * star (corr F S y v)) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    by_cases e : y ∈ T
    · rw [g.outside f hv hy (disjoint_left.mp sep e),star_zero,mul_zero]
    · rw [h.outside f hu hy e,zero_mul]
  rw [f.pairing h.rows g.rows] at zero
  exact (mul_eq_zero.mp zero).resolve_left (Nat.cast_ne_zero.mpr
    (card_pos.mpr (h.nt.mono h.cols)).ne')

end OrderFour.Rect
