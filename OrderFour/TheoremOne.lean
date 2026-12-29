import OrderFour.LiteralDigits
set_option autoImplicit false
noncomputable section
namespace OrderFour.Statement
open Finset Tiling
open scoped Classical
variable {N p q a b d : ℕ} {X Y : Finset (ZMod N)}


theorem reflect {X Y : Finset (ZMod N)}
    (count : (Pure.positions p d Y).card=Y.card.factorization p)
    (shape : Pure.positions p d X=Pure.flip (Pure.positions p d Y)) :
    mirrors p d X Y := by
  rw [mirrors,character_zeros,character_zeros,shape]
  exact ⟨count,fun _ => Pure.mem_flip⟩

variable [NeZero p] [NeZero q]

/-- A statement independent of the internal representation of
spectral pairs, zeros, the CRT product and the digit charts. -/
theorem theorem_one (hp : p.Prime) (hq : q.Prime) (odd : 2<p) (lt : p<q)
    (Y : Finset (ZMod (4*p^a*q^b))) (two : Y.card%4=2)
    (existsPartner : ∃ X, FourierPair X Y) :
    (∃ u ≤ a, ∃ v ≤ b, Y.card=2*p^u*q^v) ∧
    Y.card ∣ 4*p^a*q^b ∧ separated p q a b Y ∧
    ∀ X, FourierPair X Y →
      mirrors 2 2 X Y ∧ mirrors p a X Y ∧ mirrors q b X Y ∧
      separated p q a b X ∧ uniqueSums X (digits p q a b Y) := by
  let h : Primes p q := ⟨hp,hq,odd,lt⟩
  obtain ⟨X,f⟩ := existsPartner
  have sp := (spectral_iff two).mp f
  obtain ⟨div,size,_⟩ := Paper.finite h Y two X sp
  refine ⟨size,div,own h (Paper.own_digits h sp two).2,?_⟩
  intro Z pair
  have spec := (spectral_iff two).mp pair
  obtain ⟨_,_,l,r,s,c,d,g,_,_,tile⟩ := Paper.finite h Y two Z spec
  rw [specified_digits h]
  exact ⟨reflect l c,reflect r d,reflect s g,own h (Paper.own_digits h spec two).1,tile⟩

end OrderFour.Statement
