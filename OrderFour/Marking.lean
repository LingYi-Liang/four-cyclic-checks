import OrderFour.Endpoint
import OrderFour.Stops
import OrderFour.Atoms

/- The bridge from local edge data to actual Fourier zeros. An
edge carries its own two odd masks and choice of binary digit.
No global selection or Fourier vanishing is assumed. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour
open Tiling OrderFour.Pure Finset
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)}

theorem marked_zero (h : Primes p q) (S : Finset (Fin 2)) (T : Finset (Fin a))
    (U : Finset (Fin b)) (size : A.card = count (p:=p) (q:=q) S T U)
    (sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → separates (h.coords a b) S T U x y) :
    S ⊆ positions 2 2 A ∧ T ⊆ positions p a A ∧ U ⊆ positions q b A := by
  have tile : Function.Bijective
      (fun z : ↥A × ↥(complement (h.coords a b) S T U) => z.1.val + z.2.val) :=
    common _ S T U A size sep
  let c := h.coords a b
  have fix (t) (mt : t ∈ complement c S T U) : (chart c S T U t).1 = 0 :=
    (Digits.memZero _ _).mp mt
  have d₂ : 2^2 ∣ 4*p^a*q^b := dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  have dp : p^a ∣ 4*p^a*q^b := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  have dq : q^b ∣ 4*p^a*q^b := Nat.dvd_mul_left _ _
  let second := (RingHom.fst (ZMod (2^2) × ZMod (p^a)) (ZMod (q^b))).comp c.toRingHom
  refine ⟨vanish Nat.prime_two d₂ ((RingHom.fst _ _).comp second) S tile ?_,
    vanish h.left dp ((RingHom.snd _ _).comp second) T tile ?_,
    vanish h.right dq ((RingHom.snd _ _).comp c.toRingHom) U tile ?_⟩
  · exact fun t ht => congrArg (fun v => v.1.1) (fix t ht)
  · exact fun t ht => congrArg (fun v => v.1.2) (fix t ht)
  · exact fun t ht => congrArg Prod.snd (fix t ht)

omit [NeZero p] [NeZero q] in
theorem Digits.Hit.weaken {r n : ℕ} [NeZero r] {x y : ZMod (r^n)}
    {S T : Finset (Fin n)} (h : Digits.Hit S x y) (le : S ⊆ T) : Digits.Hit T x y := by
  obtain ⟨i,hi⟩ := h
  exact ⟨⟨i.val,le i.property⟩,hi⟩

omit [NeZero p] [NeZero q] in
theorem reflected_subset {d : ℕ} {S T : Finset (Fin d)} (sub : flip S ⊆ T) :
    S ⊆ flip T := by
  intro i hi
  exact mem_flip.mpr (sub (mem_flip.mpr (by simpa using hi)))

theorem hit_from_uniform (h : Primes p q) (S : Finset (Fin 2)) (T : Finset (Fin a))
    (U : Finset (Fin b)) (size : B.card = count (p:=p) (q:=q) S T U)
    (row : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → separates (h.coords a b) S T U x y)
    (col : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      separates (h.coords a b) (flip S) (flip T) (flip U) x y) : Hits h A B := by
  obtain ⟨i,j,k⟩ := marked_zero (A:=B) h (flip S) (flip T) (flip U)
    (by simpa only [count,card_flip] using size) col
  intro x hx y hy ne
  rcases row x hx y hy ne with f|f|f
  · exact Or.inl (f.weaken (reflected_subset i))
  · exact Or.inr (Or.inl (f.weaken (reflected_subset j)))
  · exact Or.inr (Or.inr (f.weaken (reflected_subset k)))

end OrderFour
