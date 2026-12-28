import OrderFour.Arithmetic
set_option autoImplicit false
noncomputable section
namespace OrderFour.Contrast
open Finset Polynomial
variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]

def groupWeight (w : ι → ℤ) (v : ι → ℕ) (j : ZMod n) : ℤ :=
  ∑ i with (v i:ZMod n) = j, w i

theorem weighted (w : ι → ℤ) (v : ι → ℕ) {z : ℂ} (pr : IsPrimitiveRoot z n)
    (zero : ∑ i, (w i:ℂ) * z^(v i) = 0) : coeff (groupWeight w v : ZMod n → ℤ) 1 = 0 := by
  let P : ℤ[X] := ∑ i, C (w i)*X^(v i)
  have van : aeval z P = 0 := by simpa [P] using zero
  have prim : IsPrimitiveRoot (ZMod.stdAddChar (1:ZMod n)) n := by
    simpa only [ZMod.addOrderOf_one] using primitiveChar (1:ZMod n)
  have eq := Pure.transfer (NeZero.pos n) pr prim van
  have sum : (∑ i, (w i:ℂ)*ZMod.stdAddChar (v i:ZMod n)) = 0 := by
    simpa [P,← AddChar.map_nsmul_eq_pow,nsmul_one] using eq
  refine Eq.trans ?_ sum
  rw [← sum_fiberwise univ (fun i => (v i:ZMod n))]
  unfold coeff
  refine sum_congr rfl fun j _ => ?_
  rw [mul_one,groupWeight,Int.cast_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

end OrderFour.Contrast
