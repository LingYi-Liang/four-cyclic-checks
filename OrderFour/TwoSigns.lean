import OrderFour.LastGate
import OrderFour.DirectMask


set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {A B : Finset (Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

theorem Oriented.population {e} (c : Oriented h e u v A B f)
    (sp : Spectral A B) : A.card=2*p^u*q^v := by
  obtain ⟨y,hy⟩ := sp.symm.1
  let j : ↥B := ⟨y,hy⟩
  have d := c.rows.initial sp j
  have total := split_card univ (fun x => c.rows.group x j)
  rw [(d.valid false).size,(d.valid true).size,card_univ,Fintype.card_coe,
    ← two_mul,← mul_assoc] at total
  exact total.symm

omit [NeZero p] [NeZero q] in
theorem same_counts (h : Primes p q) {u' v'} (eq : 2*p^u*q^v=2*p^u'*q^v') :
    u=u' ∧ v=v' := by
  rw [Nat.mul_assoc,Nat.mul_assoc] at eq
  have d := Nat.mul_left_cancel (by decide : 0<2) eq
  have g := congrArg Nat.factorization d
  have hh := h.left.ne_zero
  have kr := h.right.ne_zero
  rw [Nat.factorization_mul (pow_ne_zero _ hh) (pow_ne_zero _ kr),
    Nat.factorization_mul (pow_ne_zero _ hh) (pow_ne_zero _ kr),
    h.left.factorization_pow,h.right.factorization_pow,
    h.left.factorization_pow,h.right.factorization_pow] at g
  exact ⟨by simpa [h.lt.ne.symm] using DFunLike.congr_fun g p,
          by simpa [h.lt.ne] using DFunLike.congr_fun g q⟩

/-- Input from a single sign matrix, with its own two mask counts,
its own directions and its own choices of operations. -/
structure OneSign (h : Primes p q) (A B : Finset (Cyclic p q a b)) (e : Bool) where
  u : ℕ
  v : ℕ
  polar : ↥A → ↥B → Bool
  data : Oriented h e u v A B polar
  high : Direct.Cover A B e polar
  low : Direct.Cover B A e (Direct.rev polar)

/-- All comparisons between the two sign matrices are conclusions. -/
theorem OneSign.combine (sp : Spectral A B) (two : B.card%4=2)
    (c : OneSign h A B false) (d : OneSign h A B true)
    (lr : Last c.data.rows c.data.cols) (rl : Last c.data.cols c.data.rows) :
    Nonempty (Filters h A B) := by
  obtain ⟨u,v,f,C,F,G⟩ := c
  obtain ⟨u',v',g,D,H,I⟩ := d
  have even : 2 ∣ A.card := by rw [sp.2.1];omega
  have eq := Direct.same_type (Nat.mul_assoc 4 (p^a) (q^b)) sp even F G H I
  subst g
  obtain ⟨rfl,rfl⟩ := same_counts h ((C.population sp).symm.trans (D.population sp))
  exact C.combine sp D lr rl

def OneSignConstruction (h : Primes p q) (a b : ℕ) : Prop :=
  ∀ A B : Finset (Cyclic p q a b), Spectral A B → B.card % 4 = 2 → 6 ≤ B.card →
    ∀ e : Bool, ∃ s : OneSign h A B e, Last s.data.rows s.data.cols ∧
      Last s.data.cols s.data.rows

theorem OneSignConstruction.filters (w : OneSignConstruction h a b) :
    FilterConstruction h a b := by
  intro A B sp two size
  obtain ⟨c,hc,hd⟩ := w A B sp two size false
  obtain ⟨d,_⟩ := w A B sp two size true
  exact c.combine sp two d hc hd

end OrderFour.Selections
