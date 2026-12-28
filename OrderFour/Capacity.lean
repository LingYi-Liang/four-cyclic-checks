import OrderFour.Pure
import OrderFour.Tiling
import OrderFour.Spectral

/- There is a single unresolved geometric issue for the finite
theorem in this reduction. Each actual difference must have a
primary component where the other member has a pure Fourier zero. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour
open Tiling OrderFour.Pure Finset

structure Primes (p q : ℕ) : Prop where
  left : p.Prime
  right : q.Prime
  odd : 2 < p
  lt : p < q

variable {p q a b : ℕ}

theorem Primes.cp (h : Primes p q) : Nat.Coprime 2 p :=
  (Nat.coprime_primes Nat.prime_two h.left).mpr h.odd.ne

theorem Primes.cq (h : Primes p q) : Nat.Coprime 2 q :=
  (Nat.coprime_primes Nat.prime_two h.right).mpr (h.odd.trans h.lt).ne

theorem Primes.pq (h : Primes p q) : Nat.Coprime p q :=
  (Nat.coprime_primes h.left h.right).mpr h.lt.ne

def Primes.coords (h : Primes p q) (a b : ℕ) : Cyclic p q a b ≃+* Space p q a b :=
  crt (h.cp.pow 2 a) ((h.cq.pow 2 b).mul_left (h.pq.pow a b))

variable [NeZero p] [NeZero q]
variable (h : Primes p q) (A B : Finset (Cyclic p q a b))

def canonical := complement (h.coords a b) (flip (positions 2 2 B))
  (flip (positions p a B)) (flip (positions q b B))

def mass := count (p:=p) (q:=q) (positions 2 2 B) (positions p a B) (positions q b B)

def Hits : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → separates (h.coords a b)
    (flip (positions 2 2 B)) (flip (positions p a B)) (flip (positions q b B)) x y

omit [NeZero p] [NeZero q] in
include h in
theorem mass_dvd : mass B ∣ B.card := by
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd ((h.cq.pow _ _).mul_left (h.pq.pow _ _))
  · exact (h.cp.pow _ _).mul_dvd_of_dvd_of_dvd
      (divides Nat.prime_two _ B) (divides h.left _ B)
  · exact divides h.right _ B

theorem mass_coverage :
    mass B * (canonical h B).card = 4*p^a*q^b := by
  simpa only [mass,canonical,count,card_flip] using coverage (h.coords a b)
    (flip (positions 2 2 B)) (flip (positions p a B)) (flip (positions q b B))

variable {h A B}

theorem Hits.lower (hit : Hits h A B) : A.card ≤ mass B := by
  let c := h.coords a b
  let S := flip (positions 2 2 B)
  let T := flip (positions p a B)
  let U := flip (positions q b B)
  let key := fun x : ↥A => (chart c S T U x.val).1
  have inj : Function.Injective key := by
    intro x y e
    by_contra bad
    have neq : x.val ≠ y.val := fun z => bad (Subtype.ext z)
    rcases hit x.val x.property y.val y.property neq with l|r|s
    · exact Digits.hit_ne S l (congrArg (fun u => u.1.1) e)
    · exact Digits.hit_ne T r (congrArg (fun u => u.1.2) e)
    · exact Digits.hit_ne U s (congrArg Prod.snd e)
  have le := Fintype.card_le_of_injective key inj
  simpa only [Fintype.card_coe,Fintype.card_prod,Digits.Letters,Fintype.card_fun,
    Fintype.card_fin,S,T,U,card_flip,mass,count] using le

theorem Hits.exact (hit : Hits h A B) (sp : Spectral A B) : A.card = mass B :=
  le_antisymm hit.lower (Nat.le_of_dvd (card_pos.mpr sp.1) (sp.2.1.symm ▸ mass_dvd h B))

theorem Hits.bijective (hit : Hits h A B) (sp : Spectral A B) :
    Function.Bijective (fun z : ↥A × ↥(canonical h B) => z.1.val + z.2.val) := by
  apply common (h.coords a b) (flip (positions 2 2 B))
    (flip (positions p a B)) (flip (positions q b B)) A _ hit
  simpa only [count,card_flip,mass] using hit.exact sp

theorem Hits.tiles (hit : Hits h A B) (sp : Spectral A B) : Tiles A (canonical h B) := by
  intro z
  obtain ⟨t,ht⟩ := (hit.bijective sp).2 z
  exact ⟨t,ht,fun y hy => (hit.bijective sp).1 (hy.trans ht.symm)⟩

end OrderFour
