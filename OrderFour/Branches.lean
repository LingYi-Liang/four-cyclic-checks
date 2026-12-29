import OrderFour.Residues
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {N p q a b : ℕ} {B : Finset (ZMod N)}

theorem deeper {i j : ℕ} (p : ℕ) (B : Finset (ZMod N)) {n m : ℕ} (le : i ≤ j)
    (hm : m ≡ n [MOD p^i]) : bucket p B j m ⊆ bucket p B i n := by
  intro x hx
  obtain ⟨mem,rel⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem,(Nat.ModEq.of_dvd (pow_dvd_pow p le) rel).trans hm⟩

theorem sum_children (p : ℕ) (B : Finset (ZMod N)) {i n : ℕ} (y : Fin p → ℕ)
    (inside : ∀ k, y k ≡ n [MOD p^i])
    (sep : ∀ k l, y k ≡ y l [MOD p^(i+1)] → k=l)
    {m : ℕ} (lower : ∀ k, m ≤ (bucket p B (i+1) (y k)).card) :
    p*m ≤ (bucket p B i n).card := by
  let f k := bucket p B (i+1) (y k)
  have dj : Set.PairwiseDisjoint (↑(univ : Finset (Fin p)) : Set _) f := by
    intro k _ l _ ne
    exact disjoint_left.mpr fun u hu hv => ne (sep _ _
      ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2))
  have sub : univ.biUnion f ⊆ bucket p B i n := by
    intro t ht
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp ht
    exact deeper p B (Nat.le_succ _) (inside k) hk
  have h := card_le_card sub
  rw [card_biUnion dj] at h
  have l := sum_le_sum (s:=(univ : Finset (Fin p))) (f:=fun _ => m) (g:=fun k => (f k).card)
    (fun k _ => lower k)
  simpa using l.trans h

theorem grow [NeZero p] (hp : p.Prime) {j : Fin a} (z : j ∈ positions p a B)
    (n : ℕ) : p*(bucket p B (j.val+1) n).card ≤ (bucket p B j.val n).card := by
  let y := fun k : Fin p => p^j.val*k.val+n
  have mem (k) : y k ≡ n [MOD p^j.val] := Nat.ModEq.modulus_mul_add
  apply sum_children p B y mem _ (fun k => (uniform hp z n _ (mem k).symm).le)
  intro k l eq
  have sub : p^j.val*k.val ≡ p^j.val*l.val [MOD p^(j.val+1)] := eq.add_right_cancel' n
  rw [pow_succ] at sub
  have e : k.val ≡ l.val [MOD p] := sub.mul_left_cancel' (pow_ne_zero _ hp.ne_zero)
  exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt k.isLt,Nat.mod_eq_of_lt l.isLt] using e)

end OrderFour.Small
