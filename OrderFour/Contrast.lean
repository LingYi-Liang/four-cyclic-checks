import OrderFour.Character
import Mathlib.Analysis.Fourier.ZMod

/- Exact cyclotomic comparison on integral tables by finite differences.
No choice of a basis for a compositum of number fields is needed. -/
set_option autoImplicit false
namespace OrderFour.Contrast
open Finset Polynomial
variable {n : ℕ} [NeZero n]

def diff (s : ZMod n) (f : ZMod n → ℤ) (x : ZMod n) : ℤ := f x - f (x+s)

def differences : List (ZMod n) → (ZMod n → ℤ) → ZMod n → ℤ
  | [], f => f
  | s::ss, f => diff s (differences ss f)

noncomputable def coeff (f : ZMod n → ℤ) (r : ZMod n) : ℂ :=
  ∑ x, (f x:ℂ) * ZMod.stdAddChar (x*r)

theorem ext_zero {f : ZMod n → ℤ} (h : ∀ r, coeff f r = 0) : f = 0 := by
  let g := fun x => (f x:ℂ)
  have hz : ZMod.dft g = 0 := by
    funext k
    simpa only [ZMod.dft_apply,smul_eq_mul,coeff,g,mul_neg,Pi.zero_apply,
      mul_comm (f _ : ℂ)] using h (-k)
  have e := ZMod.dft.injective (hz.trans (map_zero _).symm)
  funext x
  have eq : (f x : ℂ) = 0 := congrFun e x
  exact Int.cast_eq_zero.mp eq

theorem coeff_diff (s : ZMod n) (f : ZMod n → ℤ) (r : ZMod n) :
    coeff (diff s f) r = (1-ZMod.stdAddChar (-(s*r))) * coeff f r := by
  simp only [coeff,diff,Int.cast_sub,sub_mul,sum_sub_distrib,one_mul]
  congr 1
  rw [Finset.mul_sum]
  have h := Equiv.sum_comp (Equiv.addRight s)
    (fun x => ZMod.stdAddChar (-(s*r)) * ((f x:ℂ)*ZMod.stdAddChar (x*r)))
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h
  change (f (x+s):ℂ) * ZMod.stdAddChar (x*r) =
      ZMod.stdAddChar (-(s*r)) * ((f (x+s):ℂ) * ZMod.stdAddChar ((x+s)*r))
  rw [mul_left_comm,← AddChar.map_add_eq_mul,add_mul,add_comm (x*r),← add_assoc,neg_add_cancel,zero_add]

theorem zero_differences (s : List (ZMod n)) (f : ZMod n → ℤ) (r : ZMod n) :
    coeff (differences s f) r = 0 ↔ coeff f r = 0 ∨ ∃ t ∈ s, t*r = 0 := by
  induction s with
  | nil => simp [differences]
  | cons t s ih =>
    have test : 1 - ZMod.stdAddChar (-(t*r)) = 0 ↔ t*r = 0 := by
      rw [sub_eq_zero,← AddChar.map_zero_eq_one (ZMod.stdAddChar (N:=n)),
        ZMod.injective_stdAddChar.eq_iff,eq_comm,neg_eq_zero]
    rw [differences,coeff_diff,mul_eq_zero,test,ih]
    simp only [List.mem_cons]
    grind

theorem galois (f : ZMod n → ℤ) (h : coeff f 1 = 0) (r : ZMod n)
    (cop : r.val.Coprime n) : coeff f r = 0 := by
  let P : ℤ[X] := ∑ x : ZMod n, C (f x) * X^x.val
  have rep (c : ZMod n) : aeval (ZMod.stdAddChar c) P = coeff f c := by
    simp [P,coeff,map_sum,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  have pr : IsPrimitiveRoot (ZMod.stdAddChar (1:ZMod n)) n := by
    simpa only [ZMod.addOrderOf_one] using primitiveChar (1:ZMod n)
  have nr := pr.pow_of_coprime r.val cop
  rw [← AddChar.map_nsmul_eq_pow,nsmul_one,ZMod.natCast_zmod_val] at nr
  rw [← rep]
  exact Pure.transfer (NeZero.pos n) pr nr ((rep _).trans h)

theorem compare (f : ZMod n → ℤ) (s : List (ZMod n))
    (cover : ∀ p : ℕ, p.Prime → p ∣ n → ∃ t ∈ s, (p:ZMod n)*t=0)
    (nz : ∀ t ∈ s, t ≠ 0) :
    coeff f 1 = 0 ↔ differences s f = 0 := by
  constructor
  · intro hz
    apply ext_zero
    intro r
    rw [zero_differences]
    by_cases c : r.val.Coprime n
    · exact Or.inl (galois f hz r c)
    obtain ⟨p,hp,pr,pn⟩ := Nat.Prime.not_coprime_iff_dvd.mp c
    obtain ⟨t,ht,pt⟩ := cover p hp pn
    obtain ⟨a,ha⟩ := pr
    have e : r = (p:ZMod n)*a := by
      calc
        r = (r.val:ZMod n) := (ZMod.natCast_zmod_val _).symm
        _ = _ := by rw [ha,Nat.cast_mul]
    exact Or.inr ⟨t,ht,by rw [e,← mul_assoc,mul_comm t,pt,zero_mul]⟩
  · intro h
    have hz : coeff (differences s f) 1 = 0 := by simp [h,coeff]
    exact ((zero_differences _ _ _).mp hz).resolve_right
      (by rintro ⟨t,ht,e⟩; exact nz t ht (by simpa using e))

def steps (n : ℕ) : List (ZMod n) := n.primeFactorsList.dedup.map (fun p => ↑(n/p))

theorem table (f : ZMod n → ℤ) : coeff f 1 = 0 ↔ differences (steps n) f = 0 := by
  apply compare
  · intro p hp pn
    refine ⟨↑(n/p), List.mem_map.mpr ⟨p,List.mem_dedup.mpr
      (Nat.mem_primeFactorsList'.mpr ⟨hp,pn,NeZero.ne n⟩),rfl⟩,?_⟩
    rw [← Nat.cast_mul,Nat.mul_div_cancel' pn,ZMod.natCast_self]
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨pr,pn,_⟩ := Nat.mem_primeFactorsList'.mp (List.mem_dedup.mp hp)
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.div_lt_self (NeZero.pos n) pr.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) pn) pr.pos) h)

end OrderFour.Contrast
