import OrderFour.Twice
import OrderFour.DualMask
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool}

variable {D' W' : Finset (ZMod N)} {r' t' : ZMod N → Bool}

omit [NeZero N] in
theorem sum_full (f : Pairing A B F) (sat : Saturated A B F D W)
    (dc : D ⊆ D') (sub : D' ⊆ A) {z w} (hz : z ∈ D) (hw : w ∈ W) :
    (∑ x ∈ D', ∑ y ∈ W, block F z w x y) = B.card := by
  have vanish (x) (hx : x ∈ D') (no : x ∉ D) : ∑ y ∈ W, block F z w x y = 0 := by
    have t := (sat.reverse f).outside f.col hz (sub hx) no
    unfold block
    rw [← sum_mul,← sum_mul]
    change corr (fun y x => F x y) W x z * _ * _ = _
    rw [t,zero_mul,zero_mul]
  rw [← sum_subset dc vanish]
  have near (x) (hx : x ∈ D) : ∑ y ∈ W, block F z w x y = (W.card:ℂ) := by
    have h (y) (hy : y ∈ W) : block F z w x y=1 :=
      block_unit f.row (sat.rank x hx z hz y hy w hw)
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl near,sum_const,nsmul_eq_mul,← Nat.cast_mul,sat.size]

set_option maxHeartbeats 900000 in
theorem integral_term (e : Bool) (x z y w : ZMod N) :
    IsIntegral ℤ (block (twisted (shearPhase e)) z w x y) := by
  have f (s t : ZMod N) : IsIntegral ℤ (twisted (shearPhase e) s t) := by
    unfold twisted
    refine ((primitiveChar (s*t)).isIntegral (addOrderOf_pos _)).mul ?_
    have h := Complex.isPrimitiveRoot_I.isIntegral (by decide)
    unfold shearPhase
    split
    · cases e
      · exact h.neg
      · exact h
    · simpa using (isIntegral_natCast (R:=ℤ) (B:=ℂ) 1)
  have g (s t : ZMod N) : IsIntegral ℤ (star (twisted (shearPhase e) s t)) := by
    rw [twisted,star_mul,star_char]
    refine IsIntegral.mul ?_ ((primitiveChar (-(s*t))).isIntegral (addOrderOf_pos _))
    have h := Complex.isPrimitiveRoot_I.isIntegral (by decide)
    unfold shearPhase
    split
    · cases e <;> simp only [Bool.false_eq_true,if_false,if_true,map_neg,
        ← starRingEnd_apply,Complex.conj_I,neg_neg]
      · exact h
      · exact h.neg
    · rw [star_one];simpa using (isIntegral_natCast (R:=ℤ) (B:=ℂ) 1)
  exact (((f _ _).mul (g _ _)).mul (g _ _)).mul (f _ _)

/-- A high rectangle followed by a low rectangle forces an
algebraic-integer quarter. This also excludes both types at one
gate by taking equal rectangles. -/
theorem nested (sp : Spectral A B) (eq : N=4*M)
    (one : Switch M A B e D W r t) (two : Switch M A B e D' W' r' t')
    (h : ByLow W t) (l : ByLow D' r') (rows : D' ⊆ D) (cols : W ⊆ W') :
    4 ∣ B.card := by
  let F := twisted (N:=N) (shearPhase e)
  have sym (x y) : F x y=F y x := congrArg Reduction.coeffs.subtype
    (Direct.entry_swap e x y)
  obtain ⟨z,hz⟩ := (two.cols false).nr
  obtain ⟨w,hw⟩ := (one.rows false).nt
  have pair := Pairing.signed sp eq e
  let X := half D bit (bit z)
  let Y := half W' bit (bit w)
  let S := X.filter (fun x => r x=r z)
  let T := Y.filter (fun y => t' y=t' w)
  let g := block F z w
  obtain ⟨i,hi⟩ := (two.reverse sp eq).classify l (bit z)
  have sat : Saturated A B F (half D' bit (bit z)) W' := by rw [hi];exact two.rows _
  have total : (∑ x ∈ X, ∑ y ∈ W', g x y) = B.card :=
    sum_full pair sat (fun x hx => mem_filter.mpr
      ⟨rows (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
      ((filter_subset _ _).trans (one.cols false).rows) (mem_filter.mpr ⟨hz,rfl⟩) (cols hw)
  have first : (∑ x ∈ X, ∑ y ∈ Y, g x y) = B.card := by
    rw [sum_comm,← total,sum_comm (s:=X)]
    refine sum_subset (filter_subset _ _) fun y hy no => ?_
    have ne : bit y ≠ bit w := fun e => no (mem_filter.mpr ⟨hy,e⟩)
    exact one.column_sum sp eq h (sat.cols hy) hw ne z (bit z)
  have left (y) (hy : y ∈ Y) : ∑ x ∈ X, g x y = 2 * ∑ x ∈ S, g x y :=
    one.double sp eq h (rows hz) hw (sat.cols (mem_filter.mp hy).1) (mem_filter.mp hy).2 _
  have right (x) (hx : x ∈ S) : ∑ y ∈ Y, g x y = 2 * ∑ y ∈ T, g x y := by
    have hxx := (mem_filter.mp (mem_filter.mp hx).1)
    have vv := (two.reverse sp eq).double sp.symm eq l (cols hw) hz
      ((one.cols false).rows hxx.1) hxx.2 (bit w)
    have localEq (y) : g x y = block F w z y x := block_swap sym _ _ _ _
    simp_rw [localEq]
    exact vv
  rw [sum_comm,sum_congr rfl left,← mul_sum,sum_comm,sum_congr rfl right,
      ← mul_sum,← mul_assoc,show (2:ℂ)*2=4 by norm_num] at first
  exact Quarter.integralQuarter B.card _ (IsIntegral.sum _
    (fun x _ => IsIntegral.sum _ (fun y _ => integral_term e x z y w))) first

theorem Switch.unique (gate : Switch M A B e D W r t)
    (sp : Spectral A B) (eq : N=4*M) (two : B.card%4=2) (high : ByLow W t) :
    ¬ ByLow D r := by
  intro low
  have := nested sp eq gate gate high low Subset.rfl Subset.rfl
  omega

end OrderFour.Changes
