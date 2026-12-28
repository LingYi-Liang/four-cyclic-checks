import OrderFour.Capacity
import OrderFour.Reflection

/- Assemble all conclusions of Theorem 1.1 from the first-difference
property. The masks are evaluated on the actual members of the pair.
The proof needs this property in one orientation only. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour
open Tiling OrderFour.Pure Finset

variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {h : Primes p q} {A B : Finset (Cyclic p q a b)}

theorem Hits.dvd (hit : Hits h A B) (sp : Spectral A B) : B.card ∣ 4*p^a*q^b :=
  ⟨(canonical h B).card,by rw [← sp.2.1,hit.exact sp,mass_coverage]⟩

theorem Hits.inclusions (hit : Hits h A B) (sp : Spectral A B) :
    flip (positions 2 2 B) ⊆ positions 2 2 A ∧
    flip (positions p a B) ⊆ positions p a A ∧
    flip (positions q b B) ⊆ positions q b A := by
  let c := h.coords a b
  let S := flip (positions 2 2 B)
  let T := flip (positions p a B)
  let U := flip (positions q b B)
  have fix (t) (mt : t ∈ canonical h B) : (chart c S T U t).1 = 0 :=
    (Digits.memZero _ _).mp mt
  have d₂ : 2^2 ∣ 4*p^a*q^b := dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  have dp : p^a ∣ 4*p^a*q^b := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  have dq : q^b ∣ 4*p^a*q^b := Nat.dvd_mul_left _ _
  let second := (RingHom.fst (ZMod (2^2) × ZMod (p^a)) (ZMod (q^b))).comp c.toRingHom
  refine ⟨vanish Nat.prime_two d₂ ((RingHom.fst _ _).comp second) S (hit.bijective sp) ?_,
    vanish h.left dp ((RingHom.snd _ _).comp second) T (hit.bijective sp) ?_,
    vanish h.right dq ((RingHom.snd _ _).comp c.toRingHom) U (hit.bijective sp) ?_⟩
  · exact fun t ht => congrArg (fun v => v.1.1) (fix t ht)
  · exact fun t ht => congrArg (fun v => v.1.2) (fix t ht)
  · exact fun t ht => congrArg Prod.snd (fix t ht)

omit [NeZero p] [NeZero q] in
private theorem factor_counts (h : Primes p q) (B : Finset (Cyclic p q a b)) :
    (mass B).factorization 2 = (positions 2 2 B).card ∧
    (mass B).factorization p = (positions p a B).card ∧
    (mass B).factorization q = (positions q b B).card := by
  have hp := h.left.ne_zero
  have hq := h.right.ne_zero
  have pq := h.lt.ne
  have p2 := h.odd.ne
  have q2 := (h.odd.trans h.lt).ne
  have f (u v w : ℕ) : (2^u * p^v * q^w).factorization =
      Finsupp.single 2 u + Finsupp.single p v + Finsupp.single q w := by
    rw [Nat.factorization_mul (mul_ne_zero (by exact pow_ne_zero _ (by decide)) (pow_ne_zero _ hp))
      (pow_ne_zero _ hq), Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp),
      Nat.prime_two.factorization_pow, h.left.factorization_pow,h.right.factorization_pow]
  simp [mass,count,f,pq,pq.symm,p2,p2.symm,q2,q2.symm]

theorem Hits.valuations (hit : Hits h A B) (sp : Spectral A B) :
    B.card.factorization 2 = (positions 2 2 B).card ∧
    B.card.factorization p = (positions p a B).card ∧
    B.card.factorization q = (positions q b B).card := by
  have eq : B.card = mass B := sp.2.1.symm.trans (hit.exact sp)
  rw [eq]; exact factor_counts h B

theorem Hits.mirror (hit : Hits h A B) (sp : Spectral A B) :
    positions 2 2 A = flip (positions 2 2 B) ∧
    positions p a A = flip (positions p a B) ∧
    positions q b A = flip (positions q b B) := by
  obtain ⟨u,v,w⟩ := hit.inclusions sp
  have en : mass A = mass B := by
    have le : mass A ≤ A.card := Nat.le_of_dvd (card_pos.mpr sp.1) (mass_dvd h A)
    apply le_antisymm (le.trans (hit.exact sp).le)
    have a1 := card_le_card u
    have a2 := card_le_card v
    have a3 := card_le_card w
    rw [card_flip] at a1 a2 a3
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) a1)
      (Nat.pow_le_pow_right h.left.pos a2)) (Nat.pow_le_pow_right h.right.pos a3)
  obtain ⟨a2,ap,aq⟩ := factor_counts h A
  obtain ⟨b2,bp,bq⟩ := factor_counts h B
  rw [en] at a2 ap aq
  exact ⟨(eq_of_subset_of_card_le u (by rw [card_flip,← a2,b2])).symm,
     (eq_of_subset_of_card_le v (by rw [card_flip,← ap,bp])).symm,
     (eq_of_subset_of_card_le w (by rw [card_flip,← aq,bq])).symm⟩

theorem Hits.exponents (hit : Hits h A B) (sp : Spectral A B) (two : B.card % 4 = 2) :
    ∃ u ≤ a, ∃ v ≤ b, B.card = 2 * p^u * q^v := by
  have e := sp.2.1.symm.trans (hit.exact sp)
  unfold mass count at e
  have n2 : (positions 2 2 B).card ≤ 2 := by simpa using card_le_univ (positions 2 2 B)
  have one : (positions 2 2 B).card = 1 := by
    by_cases bad : (positions 2 2 B).card = 0
    · rw [bad,pow_zero,one_mul] at e
      have odd := (h.cp.pow_right (positions p a B).card).mul_right
        (h.cq.pow_right (positions q b B).card)
      rw [← e,Nat.prime_two.coprime_iff_not_dvd] at odd
      omega
    by_contra ne
    rw [show (positions 2 2 B).card = 2 by omega,show 2^2 = 4 from rfl] at e
    have dv : 4 ∣ B.card := ⟨_, e.trans (Nat.mul_assoc _ _ _)⟩
    omega
  rw [one,pow_one] at e
  exact ⟨_,by simpa using card_le_univ (positions p a B),_,
    by simpa using card_le_univ (positions q b B),e⟩

/-- The sole finite input needed by the reduction for one ambient group. -/
def FirstDifference (h : Primes p q) (a b : ℕ) : Prop :=
  ∀ A B : Finset (Cyclic p q a b), Spectral A B → B.card % 4 = 2 → Hits h A B

/-- Explicit joint conclusion for one pair, including both orientations. -/
def Conclusion (h : Primes p q) (A B : Finset (Cyclic p q a b)) : Prop :=
  B.card ∣ 4*p^a*q^b ∧
  (∃ u ≤ a, ∃ v ≤ b, B.card = 2 * p^u * q^v) ∧
  (positions 2 2 B).card = B.card.factorization 2 ∧
  (positions p a B).card = B.card.factorization p ∧
  (positions q b B).card = B.card.factorization q ∧
  positions 2 2 A = flip (positions 2 2 B) ∧
  positions p a A = flip (positions p a B) ∧
  positions q b A = flip (positions q b B) ∧
  Hits h A B ∧ Hits h B A ∧ Tiles A (canonical h B)

theorem FirstDifference.result (fd : FirstDifference h a b)
    (sp : Spectral A B) (two : B.card % 4 = 2) : Conclusion h A B := by
  have h1 := fd A B sp two
  have h2 := fd B A sp.symm (by rw [sp.2.1,two])
  obtain ⟨v,w,z⟩ := h1.valuations sp
  obtain ⟨i,j,k⟩ := h1.mirror sp
  exact ⟨h1.dvd sp,h1.exponents sp two,v.symm,w.symm,z.symm,i,j,k,h1,h2,h1.tiles sp⟩

theorem FirstDifference.common (fd : FirstDifference h a b) (B : Finset (Cyclic p q a b))
    (two : B.card % 4 = 2) : ∃ T, ∀ A, Spectral A B → Tiles A T :=
  ⟨canonical h B,fun A sp => (fd A B sp two).tiles sp⟩

end OrderFour
