import OrderFour.SizeInduction
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
open Tiling Terminal
variable {p q a b : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Cyclic p q a b)} {S U V : Finset (Place (4*p^a*q^b))}
variable {π : Cyclic p q a b →+* ZMod (p^a)} {ρ : Cyclic p q a b →+* ZMod (q^b)}
variable (h : Primes p q)


include h

/-- The size assertion in Theorem 1.1, with neither a size range
nor a hypothesis about the existence or labels of a process. -/
theorem general_size (sp : Spectral A B) (two : B.card%4=2) :
    ∃ u ≤ a, ∃ v ≤ b, B.card=2*p^u*q^v := by
  have path := partition_process h sp two false
  unfold ProcessExists at path
  obtain ⟨u,hu,v,hv,eq⟩ := path.final_size (cyclic_setting h sp two)
  exact ⟨u,hu,v,hv,by rw [eq,mul_assoc]⟩

theorem general_divisibility (sp : Spectral A B) (two : B.card%4=2) :
    B.card ∣ 4*p^a*q^b := by
  obtain ⟨u,hu,v,hv,size⟩ := general_size h sp two
  rw [size]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (by decide) (pow_dvd_pow p hu)) (pow_dvd_pow q hv)

theorem fixed_size (B : Finset (Cyclic p q a b)) (two : B.card%4=2)
    (has : ∃ A, Spectral A B) :
    ∃ u ≤ a, ∃ v ≤ b, B.card=2*p^u*q^v ∧ 4*p^a*q^b/B.card=2*p^(a-u)*q^(b-v) := by
  obtain ⟨A,sp⟩ := has
  obtain ⟨u,hu,v,hv,size⟩ := general_size h sp two
  refine ⟨u,hu,v,hv,size,?_⟩
  have fact : 4*p^a*q^b=B.card*(2*p^(a-u)*q^(b-v)) := by
    rw [size]
    calc
      _ = 4*(p^u*p^(a-u))*(q^v*q^(b-v)) := by
        rw [← pow_add,← pow_add,Nat.add_sub_of_le hu,Nat.add_sub_of_le hv]
      _ = _ := by ring
  exact Nat.div_eq_of_eq_mul_left (by omega) (fact.trans (mul_comm _ _))

end OrderFour.Process
