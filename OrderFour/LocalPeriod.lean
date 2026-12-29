import OrderFour.ReverseLine
import OrderFour.Residues
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast
variable {ι : Type} [Fintype ι] {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N}
variable {j : ℕ} [NeZero p]

/-- Equality at every pair of letters of a one-dimensional
comparison. Lower column prefixes are arbitrary. -/
theorem prime_periodic (hp : p.Prime) (g : ZMod (p^(j+1)) → ℤ)
    (zero : coeff g 1=0) (x : ZMod (p^(j+1))) (k : ℕ) :
    g x = g (x+k • (↑(p^j:ℕ):ZMod (p^(j+1)))) := by
  let n := p^(j+1)
  let t := (↑(p^j:ℕ) : ZMod n)
  have dv : p ∣ n := dvd_pow_self _ (by omega)
  have ht : t=↑(n/p) := by rw [show n/p=p^j by unfold n;rw [pow_succ,Nat.mul_div_cancel _ hp.pos]]
  have pair := canonical_step p hp dv
  rw [← ht] at pair
  have law := (Contrast.compare g [t] (by
    intro l pl dl
    have eq := ((Nat.dvd_prime hp).mp (pl.dvd_of_dvd_pow dl)).resolve_left pl.ne_one
    subst l;exact ⟨_,by simp,pair.2⟩) (by simp [pair.1])).mp zero
  have eq (y) : g y=g (y+t) := sub_eq_zero.mp (congrFun law y)
  change g x=g (x+k • t)
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,← add_assoc];exact ih.trans (eq _)

theorem local_step (hp : p.Prime) (sp : Spectral A B) (eq : N=4*M) (odd : Odd M)
    (c : Partition A B (twisted (shearPhase e)) P Q)
    (rep : ∀ i, f i ∈ Q i) (hx : x ∈ A) (hz : z ∈ A) (ne : x≠z)
    (order : addOrderOf (4 • (x-z)) = p^(j+1))
    (u : ZMod (p^(j+1))) (k : ℕ) :
    let g : ZMod (p^(j+1)) → ℤ :=
      groupWeight (weight M e P Q f x z) (fun i => (f i).val)
    g u = g (u+k • (↑(p^j:ℕ):ZMod (p^(j+1)))) :=
  prime_periodic hp _ (local_coeff sp eq odd c f rep hx hz ne order) _ _

omit [NeZero p] [Fintype ι] in
theorem sign_square (M : ℕ) (e : Bool) (x y : ZMod N) :
    colourSign M e x y * colourSign M e x y = 1 := by
  unfold colourSign
  split <;> norm_num

omit [NeZero p] [Fintype ι] in
theorem weight_abs (M : ℕ) (e : Bool) (f : ι → ZMod N) {i : ι}
    (hx : x ∈ P i) (hz : z ∈ P i) :
    |weight M e P Q f x z i| = ((Q i).card:ℤ) := by
  rw [Rect.weight,if_pos ⟨hx,hz⟩,abs_mul,abs_mul]
  have one (x y : ZMod N) : |colourSign M e x y|=1 := by
    unfold colourSign
    split <;> norm_num
  rw [one,one,one_mul,mul_one,abs_of_nonneg (by omega)]

end OrderFour.Advance
