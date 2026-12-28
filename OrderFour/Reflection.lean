import OrderFour.Pure
import OrderFour.Digits
import OrderFour.Spectral

/- If a tile complement fixes one digit to zero then it cannot
vanish at the corresponding prime power. Thus its partner must
vanish there. This is a short alternative to the child count proof. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Pure
open Finset Polynomial
variable {N p d : ℕ} [NeZero N] {A T : Finset (ZMod N)}

omit [NeZero N] in
theorem period {k : ℕ} (hk : 0 < k) {a b : ℕ} (h : a ≡ b [MOD k]) :
    root k ^ a = root k ^ b := by
  have hm (n : ℕ) : root k ^ (n % k) = root k ^ n := by
    simpa only [← (primitive hk).eq_orderOf] using pow_mod_orderOf (root k) n
  rw [← hm a,← hm b, show a%k = b%k from h]

omit [NeZero N] in
theorem fixed_nonzero (hp : p.Prime) (j : Fin d)
    (ne : T.Nonempty) (fixed : ∀ t ∈ T, t.val / p^j.val % p = 0) :
    j ∉ positions p d T := by
  intro h
  let k := p^(j.val+1)
  have pos : 0 < k := pow_pos hp.pos _
  let f : ℤ[X] := ∑ t ∈ T, X^(t.val % k)
  have fnz : f ≠ 0 := by
    intro eq
    have e : f.eval 1 = (T.card:ℤ) := by simp [f,eval_finsetSum]
    rw [eq,eval_zero] at e
    exact (Nat.cast_ne_zero.mpr (card_pos.mpr ne).ne' : (T.card:ℤ) ≠ 0) e.symm
  have deg : f.natDegree ≤ p^j.val-1 := by
    apply natDegree_sum_le_of_forall_le
    intro t ht
    rw [natDegree_X_pow]
    change t.val % p^(j.val+1) ≤ _
    rw [pow_succ,Nat.mod_mul,fixed t ht,mul_zero,add_zero]
    exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (pow_pos hp.pos _))
  have ev : aeval (root k) f = 0 := by
    have he : ∑ t ∈ T, root k ^ t.val = 0 := (mem_filter.mp h).2
    simp only [f,map_sum,map_pow,aeval_X]
    refine Eq.trans (sum_congr rfl fun t _ => ?_) he
    apply period pos
    exact Nat.mod_mod _ _
  have lo := natDegree_le_of_dvd (factor pos (primitive pos) ev) fnz
  rw [natDegree_cyclotomic, show k=p^(j.val+1) from rfl, Nat.totient_prime_pow hp (Nat.succ_pos _),
      Nat.succ_sub_one] at lo
  have le := Nat.le_mul_of_pos_right (p^j.val) (by have := hp.two_le; omega : 0 < p-1)
  have := pow_pos hp.pos j.val
  omega

theorem total_zero {k : ℕ} (hk : 1 < k) (dd : k ∣ N) :
    ∑ t : ZMod N, root k ^ t.val = 0 := by
  have pos := Nat.zero_lt_of_lt hk
  have shift (t : ZMod N) : root k ^ (t+1).val = root k ^ t.val * root k := by
    rw [← pow_succ]
    apply period pos
    apply Nat.ModEq.of_dvd dd
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp
  have sum := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun t => root k ^ t.val)
  change ∑ t : ZMod N, root k ^ (t+1).val = _ at sum
  simp_rw [shift,← sum_mul] at sum
  by_contra bad
  have e := mul_left_cancel₀ bad (sum.trans (mul_one _).symm)
  exact (primitive pos).ne_one hk e

theorem tile_zero {k : ℕ} (hk : 1 < k) (dd : k ∣ N)
    (tile : Function.Bijective (fun z : ↥A × ↥T => z.1.val + z.2.val)) :
    (∑ x ∈ A, root k ^ x.val) * (∑ y ∈ T, root k ^ y.val) = 0 := by
  let e := Equiv.ofBijective _ tile
  rw [← total_zero hk dd,← Equiv.sum_comp e,Fintype.sum_prod_type,
    ← sum_coe_sort A,← sum_coe_sort T,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [← pow_add]
  apply period (Nat.zero_lt_of_lt hk)
  apply Nat.ModEq.of_dvd dd
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [e]

theorem vanish [NeZero p] (hp : p.Prime) (hdiv : p^d ∣ N)
    (c : ZMod N →+* ZMod (p^d)) (S : Finset (Fin d))
    (tile : Function.Bijective (fun z : ↥A × ↥T => z.1.val + z.2.val))
    (fixed : ∀ t ∈ T, (Digits.split p S (c t)).1 = 0) :
    S ⊆ positions p d A := by
  intro j hj
  have ne : T.Nonempty := by
    obtain ⟨u,_⟩ := tile.2 0
    exact ⟨_,u.2.property⟩
  have h (t : ZMod N) (ht : t ∈ T) : t.val / p^j.val % p = 0 := by
    have e := Digits.split_letter S (c t) ⟨j,hj⟩
    rw [fixed t ht] at e
    have hval : (c t).val = t.val % p^d := by
      have v : c t = (t.val : ZMod (p^d)) := by rw [← map_natCast c,ZMod.natCast_zmod_val]
      rw [v,ZMod.val_natCast]
    change 0 = (c t).val / p^j.val % p at e
    have div : p^j.val*p ∣ p^d := by rw [← pow_succ]; exact Nat.pow_dvd_pow _ j.isLt
    rw [hval,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ div,
       Nat.mod_mul_right_div_self] at e
    exact e.symm
  have dd := (Nat.pow_dvd_pow p j.isLt).trans hdiv
  have z := tile_zero (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)) dd tile
  exact mem_filter.mpr ⟨mem_univ _,(mul_eq_zero.mp z).resolve_right fun e =>
    fixed_nonzero hp j ne h (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

end OrderFour.Pure
