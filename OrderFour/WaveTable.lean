import OrderFour.Horizontal
import OrderFour.Partitions
import OrderFour.Weights

/- Appendix A. The weighted identity is proved before any case
classification. Rectangles supported at both rows contribute their
actual number of columns, with their actual relative sign. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Rect
open Finset Contrast
variable {N M : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
variable {A B : Finset (ZMod N)} {R T : ι → Finset (ZMod N)}

def weight (M : ℕ) (e : Bool) (R T : ι → Finset (ZMod N)) (rep : ι → ZMod N)
    (x z : ZMod N) (i : ι) : ℤ :=
  if x ∈ R i ∧ z ∈ R i then ((T i).card:ℤ) *
    (colourSign M e x (rep i) * colourSign M e z (rep i)) else 0

theorem wave_zero {e : Bool} (sp : Spectral A B) (eq : N = 4*M) (odd : Odd M)
    (p : Partition A B (twisted (shearPhase e)) R T)
    (rep : ι → ZMod N) (r : ∀ i, rep i ∈ T i)
    {x z : ZMod N} (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z) :
    ∑ i, (weight M e R T rep x z i:ℂ) *
      ZMod.stdAddChar (horiz M (x-z)) ^ (rep i).val = 0 := by
  have id := p.identity (Pairing.signed sp eq e) rep r hx hz
  rw [if_neg ne] at id
  refine Eq.trans (sum_congr rfl fun i _ => ?_) id
  unfold weight
  split
  · rw [ratio eq odd,Int.cast_mul,Int.cast_natCast,mul_assoc]
  · rw [Int.cast_zero,zero_mul]

theorem local_coeff {e : Bool} (sp : Spectral A B) (eq : N = 4*M) (odd : Odd M)
    (p : Partition A B (twisted (shearPhase e)) R T)
    (rep : ι → ZMod N) (r : ∀ i, rep i ∈ T i)
    {x z : ZMod N} (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z)
    {n : ℕ} [NeZero n] (ord : addOrderOf (4 • (x-z)) = n) :
    coeff (groupWeight (weight M e R T rep x z) (fun i => (rep i).val) : ZMod n → ℤ) 1 = 0 := by
  have h := primitiveChar (horiz M (x-z))
  rw [horiz_order eq odd,ord] at h
  exact weighted _ _ h (wave_zero sp eq odd p rep r hx hz ne)

theorem local_contrast {e : Bool} (sp : Spectral A B) (eq : N = 4*M) (odd : Odd M)
    (p : Partition A B (twisted (shearPhase e)) R T)
    (rep : ι → ZMod N) (r : ∀ i, rep i ∈ T i)
    {x z : ZMod N} (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z)
    {n : ℕ} [NeZero n] (ord : addOrderOf (4 • (x-z)) = n) :
    differences (steps n) (groupWeight (weight M e R T rep x z) (fun i => (rep i).val)) = 0 :=
  (table _).mp (local_coeff sp eq odd p rep r hx hz ne ord)

theorem local_rectangle {e : Bool} (sp : Spectral A B) (eq : N = 4*M) (odd : Odd M)
    (p : Partition A B (twisted (shearPhase e)) R T)
    (rep : ι → ZMod N) (r : ∀ i, rep i ∈ T i)
    {x z : ZMod N} (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z)
    {u v a b n : ℕ} [NeZero n] (pu : u.Prime) (pv : v.Prime) (ha : 0 < a) (hb : 0 < b)
    (ord : addOrderOf (4 • (x-z)) = n) (size : n = u^a * v^b) :
    let f : ZMod n → ℤ := groupWeight (weight M e R T rep x z) (fun i => (rep i).val)
    ∀ j, f j + f (j+↑(n/u)+↑(n/v)) = f (j+↑(n/u)) + f (j+↑(n/v)) := by
  have du : u ∣ n := by rw [size];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have dv : v ∣ n := by rw [size];exact dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
  have cover (o : ℕ) (po : o.Prime) (do' : o ∣ n) : o=u ∨ o=v := by
    rw [size,po.dvd_mul] at do'
    rcases do' with qu|qv
    · exact Or.inl (((Nat.dvd_prime pu).mp (po.dvd_of_dvd_pow qu)).resolve_left po.ne_one)
    · exact Or.inr (((Nat.dvd_prime pv).mp (po.dvd_of_dvd_pow qv)).resolve_left po.ne_one)
  exact (rectangle pu pv du dv cover _).mp (local_coeff sp eq odd p rep r hx hz ne ord)

end OrderFour.Rect
