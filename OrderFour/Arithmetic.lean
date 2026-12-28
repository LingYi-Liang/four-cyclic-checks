import OrderFour.Mixed
import OrderFour.Contrast

/- Integer formulation of the outstanding finite comparison. This
also gives a direct characteristic-zero test for weighted tables
that can have negative coefficients. -/
set_option autoImplicit false
namespace OrderFour.Contrast
open Tiling Finset
variable {N p q a b : ℕ} [NeZero N]

def tally (B : Finset (ZMod N)) (d z : ZMod N) : ℤ :=
  ((B.filter fun y => y*d = z).card : ℤ)

theorem tally_char (B : Finset (ZMod N)) (d : ZMod N) :
    coeff (tally B d) 1 = mask B d := by
  have he := Finset.sum_fiberwise_of_maps_to' (s:=B) (t:=univ)
    (g:=fun y => y*d) (fun _ _ => mem_univ _) (ZMod.stdAddChar (N:=N))
  simpa [coeff,tally,mask,nsmul_eq_mul] using he

def cancels (B : Finset (ZMod N)) (d : ZMod N) :=
  differences (steps N) (tally B d) = 0

theorem mask_iff (B : Finset (ZMod N)) (d : ZMod N) : mask B d = 0 ↔ cancels B d := by
  rw [← tally_char,table]; rfl

def Pair (A B : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ A.card = B.card ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → cancels B (x-y)

theorem pair_iff (A B : Finset (ZMod N)) : Pair A B ↔ Spectral A B := by
  constructor
  · rintro ⟨ha,eq,h⟩
    apply Spectral.symm
    exact ⟨card_pos.mp (eq ▸ card_pos.mpr ha),eq.symm,
      fun x hx y hy ne => (mask_iff _ _).mpr (h x hx y hy ne)⟩
  · intro sp
    exact ⟨sp.1,sp.2.1,fun x hx y hy ne => (mask_iff _ _).mp (sp.symm.2.2 _ hx _ hy ne)⟩

theorem canonical_step (r : ℕ) (hp : r.Prime) (hr : r ∣ N) :
    (↑(N/r):ZMod N) ≠ 0 ∧ (r:ZMod N)*↑(N/r) = 0 := by
  constructor
  · rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.div_lt_self (NeZero.pos N) hp.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hr) hp.pos) h)
  · rw [← Nat.cast_mul,Nat.mul_div_cancel' hr,ZMod.natCast_self]

theorem rectangle {u v : ℕ} (pu : u.Prime) (pv : v.Prime)
    (du : u ∣ N) (dv : v ∣ N) (cover : ∀ r : ℕ, r.Prime → r ∣ N → r=u ∨ r=v)
    (f : ZMod N → ℤ) :
    coeff f 1 = 0 ↔ ∀ x, f x + f (x+↑(N/u)+↑(N/v)) =
      f (x+↑(N/u)) + f (x+↑(N/v)) := by
  obtain ⟨nu,ku⟩ := canonical_step u pu du
  obtain ⟨nv,kv⟩ := canonical_step v pv dv
  rw [compare f [↑(N/u),↑(N/v)] (by
        intro r pr dr
        rcases cover r pr dr with rfl|rfl
        · exact ⟨_,by simp,ku⟩
        · exact ⟨_,by simp,kv⟩)
      (by intro t ht; simp at ht; rcases ht with rfl|rfl <;> assumption)]
  rw [funext_iff]
  apply forall_congr'
  intro x
  simp only [differences,diff,Pi.zero_apply]
  omega

theorem three_steps (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (N : ℕ) [NeZero N] (eq : N=4*p^a*q^b) (f : ZMod N → ℤ) :
    coeff f 1 = 0 ↔ differences [↑(N/2),↑(N/p),↑(N/q)] f = 0 := by
  have d2 : 2 ∣ N := by rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have dp : p ∣ N := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_pow_self _ ha.ne') _) _
  have dq : q ∣ N := by rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
  obtain ⟨n2,k2⟩ := canonical_step 2 Nat.prime_two d2
  obtain ⟨np,kp⟩ := canonical_step p h.left dp
  obtain ⟨nq,kq⟩ := canonical_step q h.right dq
  apply compare
  · intro r pr dr
    rw [eq,pr.dvd_mul,pr.dvd_mul] at dr
    rcases dr with (dz|dv)|dv
    · have u : r ∣ 2 := pr.dvd_of_dvd_pow (n:=2) dz
      have e := (Nat.dvd_prime Nat.prime_two).mp u |>.resolve_left pr.ne_one
      subst r
      exact ⟨_,by simp,k2⟩
    · have e := ((Nat.dvd_prime h.left).mp (pr.dvd_of_dvd_pow dv)).resolve_left pr.ne_one
      subst r
      exact ⟨_,by simp,kp⟩
    · have e := ((Nat.dvd_prime h.right).mp (pr.dvd_of_dvd_pow dv)).resolve_left pr.ne_one
      subst r
      exact ⟨_,by simp,kq⟩
  · intro t ht
    simp at ht
    rcases ht with rfl|rfl|rfl <;> assumption

/-- Open integer target. No complex numbers, tiling, permutations or
Fourier zero sets occur in its hypotheses or conclusion. -/
def IntegerCase (p q a b : ℕ) [NeZero p] [NeZero q] :=
  ∀ A B : Finset (Cyclic p q a b), Pair A B → B.card%4=2 → 6 ≤ B.card →
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Mixed B (x-y) →
      cancels B ((p^a*q^b) • (x-y)) ∨ cancels B ((4*q^b) • (x-y)) ∨
      cancels B ((4*p^a) • (x-y))

theorem integer_iff [NeZero p] [NeZero q] :
    IntegerCase p q a b ↔ MixedCase p q a b := by
  simp only [IntegerCase,MixedCase,IsolatedZero,pair_iff,mask_iff]

theorem IntegerCase.first [NeZero p] [NeZero q] (h : Primes p q)
    (ic : IntegerCase p q a b) : FirstDifference h a b :=
  MixedCase.first h (integer_iff.mp ic)

end OrderFour.Contrast
