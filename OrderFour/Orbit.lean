import OrderFour.LocalTables
import OrderFour.WaveTable

/- From a one-step cyclotomic comparison to every subrectangle of
a top-letter table. Coordinates need not be consecutive. -/
set_option autoImplicit false
namespace OrderFour.Tables
open Contrast Finset
variable {n p q : ℕ}

def Square (f : ZMod n → ℤ) (s t : ZMod n) : Prop :=
  ∀ x, f x + f (x+s+t) = f (x+s) + f (x+t)

theorem Square.symm {f : ZMod n → ℤ} {s t} (h : Square f s t) : Square f t s := by
  intro x
  rw [show x+t+s=x+s+t by abel,add_comm (f (x+t))]
  exact h x

theorem Square.scaled {f : ZMod n → ℤ} {s t} (h : Square f s t) (a : ℕ) :
    Square f (a • s) t := by
  induction a with
  | zero => intro x; simp
  | succ a ih =>
    intro x
    rw [succ_nsmul,← add_assoc]
    have := h (x+a • s)
    have := ih x
    omega

def orbit (p q : ℕ) (f : ZMod n → ℤ) (s t x : ZMod n) (i : Fin p) (j : Fin q) : ℤ :=
  f (x+i.val • s+j.val • t)

theorem Square.all {f : ZMod n → ℤ} {s t} (h : Square f s t) (x) :
    Additive (orbit p q f s t x) := by
  intro i k j l
  have id (r : Fin p) (u : Fin q) := ((h.scaled r.val).symm.scaled u.val).symm x
  unfold orbit
  have := id i j
  have := id k l
  have := id i l
  have := id k j
  omega

variable [NeZero n]

def signedTable (p q : ℕ) (B : Finset (ZMod n)) (d x : ZMod n) :=
  orbit p q (diff (↑(n/2)) (tally B d)) (↑(n/p)) (↑(n/q)) x

theorem signed_additive (h : Primes p q) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (eq : n=4*p^a*q^b) {B : Finset (ZMod n)} {d : ZMod n} (zero : mask B d = 0)
    (x : ZMod n) : Additive (signedTable p q B d x) := by
  have law := (three_steps h ha hb n eq (tally B d)).mp ((tally_char B d).trans zero)
  have mult : Square (diff (↑(n/2)) (tally B d)) (↑(n/p)) (↑(n/q)) := by
    intro z
    have hz := congrFun law z
    simp only [differences,diff,Pi.zero_apply] at hz ⊢
    rw [show z+↑(n/2)+↑(n/p)+↑(n/q) = z+↑(n/p)+↑(n/q)+↑(n/2) by abel,
        show z+↑(n/2)+↑(n/p) = z+↑(n/p)+↑(n/2) by abel,
        show z+↑(n/2)+↑(n/q) = z+↑(n/q)+↑(n/2) by abel] at hz
    omega
  exact mult.all x

theorem signed_classification (h : Primes p q) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (eq : n=4*p^a*q^b) {B : Finset (ZMod n)} {d : ZMod n} (zero : mask B d = 0)
    (simple : Set.InjOn (fun y => y*d) B) (x : ZMod n) :
    Parallel (signedTable p q B d x) ∨ Diagonal (signedTable p q B d x) := by
  have val (w : ZMod n) : tally B d w = 0 ∨ tally B d w = 1 := by
    let S := B.filter (fun y => y*d=w)
    have h1 : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      obtain ⟨hz,hf⟩ := mem_filter.mp hz
      exact simple hy hz (he.trans hf.symm)
    change (S.card:ℤ)=0 ∨ (S.card:ℤ)=1
    omega
  apply (signed_additive h ha hb eq zero x).sign
  intro i j
  let z := x+i.val • (↑(n/p):ZMod n)+j.val • (↑(n/q):ZMod n)
  change -1 ≤ tally B d z - tally B d (z+↑(n/2)) ∧ tally B d z - tally B d (z+↑(n/2)) ≤ 1
  have := val z
  have := val (z+↑(n/2))
  omega

end OrderFour.Tables
