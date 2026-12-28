import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/- The algebra after reduction in the proof for an ambient factor 4.
   The input relations are obtained before reducing the Fourier matrices.
   This does not formalize that reduction, or the existence of a circuit. -/
set_option autoImplicit false
namespace OrderFour.Readout
variable {R : Type*} [Ring R]

theorem eraseLow (add2 : ∀ x : R, x+x=0)
    (N L D C : R) (dn : D*N=N*D) (dl : D*L=L*D) (ln : L*N=N*L)
    (fixed : C*N=N) (swap : D*C*L=C*(1-D)*L) : N*L=0 := by
  have h : D*(N*L) = N*L - D*(N*L) := by
    calc
      D*(N*L) = D*((C*N)*L) := by rw [fixed]
      _ = D*C*L*N := by rw [mul_assoc C N L, ← ln]; simp only [mul_assoc]
      _ = C*(1-D)*L*N := by rw [swap]
      _ = C*N*L - C*N*L*D := by
        simp only [mul_sub, mul_one, sub_mul]
        rw [mul_assoc C L N, ln, ← mul_assoc C N L]
        rw [mul_assoc C D L, dl, ← mul_assoc C L D, mul_assoc (C*L) D N, dn,
            ← mul_assoc (C*L) N D, mul_assoc C L N, ln, ← mul_assoc C N L]
      _ = N*L - D*(N*L) := by
        rw [fixed, ← mul_assoc D N L, dn, mul_assoc N D L, dl, ← mul_assoc N L D]
  exact (sub_eq_iff_eq_add.mp h.symm).trans (add2 _)

theorem detect (N L E F : R) (nl : N*L=0) (nf : N*F=0) (el : E*L=L*E)
    (high : (N*E+E*N)*(1-L)=(1-N)*(1-L)) :
    N*E*F=(1-L)*F := by
  have h := congrArg (fun z : R => z*F) high
  change (N*E+E*N)*(1-L)*F=(1-N)*(1-L)*F at h
  have ne : N*E*L=0 := by rw [mul_assoc,el,← mul_assoc,nl,zero_mul]
  have en : E*N*L=0 := by rw [mul_assoc,nl,mul_zero]
  have ef : E*N*F=0 := by rw [mul_assoc,nf,mul_zero]
  simpa only [add_mul,mul_sub,sub_mul,mul_one,one_mul,ne,en,ef,nl,nf,sub_zero,add_zero] using h

theorem shear (N D E F : R) (dn : D*N=N*D) (nf : N*F=0) :
    N*(E+D)*F=N*E*F := by
  rw [mul_add,add_mul,← dn,mul_assoc D N F,nf,mul_zero,add_zero]

/- The terminal parity argument requires disjoint counts for the class
   being split, and counts of the single low letter within each atom. -/
theorem oddClass {α : Type*} (s : Finset α) (n : α → ℕ)
    (h : (∑ x ∈ s, n x) % 2 = 1) :
    ∃ x ∈ s, n x % 2 = 1 := by
  by_contra hh
  have he : ∀ x ∈ s, 2 ∣ n x := by
    intro x hx
    have hn : n x % 2 ≠ 1 := fun t => hh ⟨x,hx,t⟩
    omega
  have h0 : 2 ∣ ∑ x ∈ s, n x := Finset.dvd_sum he
  omega

theorem halfObstruction (s u v : ℕ) (hs : 3 ≤ s) (hu : 0 < u)
    (fixedHalf : u ≤ v) (uniform : s*v = 2*u) : False := by
  have h := Nat.mul_le_mul_right v hs
  omega

end OrderFour.Readout
