import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/- Actual prime-power Fourier zeros. Indices in Fin d start at 0,
so the character at i has order p^(i.val+1). -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Pure
open Polynomial Finset
open scoped Classical

def root (r : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)

theorem primitive {r : ℕ} (hr : 0 < r) : IsPrimitiveRoot (root r) r :=
  Complex.isPrimitiveRoot_exp r hr.ne'

variable {N p d : ℕ}
def maskPoly (B : Finset (ZMod N)) : ℤ[X] := ∑ y ∈ B, X ^ y.val

def positions (p d : ℕ) (B : Finset (ZMod N)) : Finset (Fin d) :=
  univ.filter fun j => ∑ y ∈ B, root (p^(j.val+1)) ^ y.val = 0

def flip (S : Finset (Fin d)) := S.map Fin.revPerm.toEmbedding

theorem mem_flip {j : Fin d} {S : Finset (Fin d)} : j ∈ flip S ↔ j.rev ∈ S := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    simpa [Fin.revPerm] using hi
  · exact fun h => mem_map.mpr ⟨j.rev,h,Fin.rev_rev j⟩

@[simp] theorem flip_flip (S : Finset (Fin d)) : flip (flip S) = S := by
  ext i; rw [mem_flip,mem_flip,Fin.rev_rev]

@[simp] theorem card_flip (S : Finset (Fin d)) : (flip S).card = S.card := card_map _

theorem mem_iff {B : Finset (ZMod N)} {j : Fin d} :
    j ∈ positions p d B ↔ aeval (root (p^(j.val+1))) (maskPoly B) = 0 := by
  simp [positions,maskPoly,map_sum]

theorem value (B : Finset (ZMod N)) : (maskPoly B).eval 1 = B.card := by
  simp [maskPoly,eval_finsetSum]

theorem factor {n : ℕ} (pos : 0 < n) {z : ℂ} (h : IsPrimitiveRoot z n)
    {P : ℤ[X]} (e : aeval z P = 0) : cyclotomic n ℤ ∣ P := by
  rw [cyclotomic_eq_minpoly h pos]
  exact minpoly.isIntegrallyClosed_dvd (h.isIntegral pos) e

theorem at_root {n : ℕ} (pos : 0 < n) {z : ℂ} :
    aeval z (cyclotomic n ℤ) = 0 ↔ IsPrimitiveRoot z n := by
  rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic,← IsRoot.def,isRoot_cyclotomic_iff_charZero pos]

theorem transfer {n : ℕ} (pos : 0 < n) {z t : ℂ}
    (hz : IsPrimitiveRoot z n) (ht : IsPrimitiveRoot t n) {P : ℤ[X]}
    (e : aeval z P = 0) : aeval t P = 0 := by
  obtain ⟨Q,hQ⟩ := factor pos hz e
  rw [hQ,map_mul,(at_root pos).mpr ht,zero_mul]

theorem budget (hp : p.Prime) (S : Finset (Fin d)) (P : ℤ[X])
    (zero : ∀ i ∈ S, aeval (root (p^(i.val+1))) P = 0) :
    (p:ℤ)^S.card ∣ P.eval 1 := by
  have : Fact p.Prime := ⟨hp⟩
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i S hi ih =>
    have hn := pow_pos hp.pos (i.val+1)
    obtain ⟨Q,hQ⟩ := factor hn (primitive hn) (zero i (mem_insert_self _ _))
    have van (j : Fin d) (hj : j ∈ S) : aeval (root (p^(j.val+1))) Q = 0 := by
      have h := zero j (mem_insert_of_mem hj)
      rw [hQ,map_mul] at h
      refine (mul_eq_zero.mp h).resolve_left fun he => ?_
      have t := ((at_root hn).mp he).unique (primitive (pow_pos hp.pos (j.val+1)))
      have eq : i = j := Fin.ext (Nat.succ.inj (Nat.pow_right_injective hp.two_le t))
      exact hi (eq.symm ▸ hj)
    rw [hQ,eval_mul,eval_one_cyclotomic_prime_pow,card_insert_of_notMem hi,pow_succ']
    exact mul_dvd_mul_left _ (ih Q van)

theorem divides (hp : p.Prime) (d : ℕ) (B : Finset (ZMod N)) :
    p^(positions p d B).card ∣ B.card := by
  have h := budget hp (positions p d B) (maskPoly B) (fun _ hi => mem_iff.mp hi)
  rw [value] at h
  exact Int.natCast_dvd_natCast.mp (by simpa using h)

end OrderFour.Pure
