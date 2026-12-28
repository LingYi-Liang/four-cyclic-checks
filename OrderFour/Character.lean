import OrderFour.Capacity

/- Unit invariance and a bridge from exact character orders to the
physical first differences in the statement. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour
open OrderFour.Pure Finset Tiling
variable {N p d : ℕ} [NeZero N]

theorem primitiveChar (x : ZMod N) :
    IsPrimitiveRoot (ZMod.stdAddChar x) (addOrderOf x) := by
  constructor
  · rw [← AddChar.map_nsmul_eq_pow,addOrderOf_nsmul_eq_zero,AddChar.map_zero_eq_one]
  · intro n hn
    rw [← AddChar.map_nsmul_eq_pow,← AddChar.map_zero_eq_one (ZMod.stdAddChar (N:=N))] at hn
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ZMod.injective_stdAddChar hn)

theorem char_eval (B : Finset (ZMod N)) (d : ZMod N) :
    Polynomial.aeval (ZMod.stdAddChar d) (maskPoly B) = mask B d := by
  unfold maskPoly mask
  simp only [map_sum,map_pow,Polynomial.aeval_X,← AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul,ZMod.natCast_zmod_val]

theorem at_order (B : Finset (ZMod N)) (d : ZMod N) :
    mask B d = 0 ↔ Polynomial.aeval (root (addOrderOf d)) (maskPoly B) = 0 := by
  rw [← char_eval]
  have pos := addOrderOf_pos d
  exact ⟨transfer pos (primitiveChar _) (primitive pos),
    transfer pos (primitive pos) (primitiveChar _)⟩

theorem unit_invariance {B : Finset (ZMod N)} {d : ZMod N} (hz : mask B d = 0)
    (r : ℕ) (hr : Nat.Coprime r N) : mask B (r • d) = 0 := by
  have div : addOrderOf d ∣ N := by simpa [ZMod.card] using (addOrderOf_dvd_card (x:=d))
  rw [← char_eval,AddChar.map_nsmul_eq_pow]
  exact transfer (addOrderOf_pos d) (primitiveChar d)
    ((primitiveChar d).pow_of_coprime r (Nat.Coprime.coprime_dvd_right div hr))
    ((char_eval B d).trans hz)

omit [NeZero N] in
theorem order_mod [NeZero p] (x y : ZMod (p^d)) {j k : ℕ} (sum : j+k=d) :
    addOrderOf (x-y) ∣ p^j ↔ x.val ≡ y.val [MOD p^k] := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_sub,sub_eq_zero,nsmul_eq_mul,nsmul_eq_mul]
  have eq : p^d = p^j*p^k := by rw [← pow_add,sum]
  have z : ((p^j * x.val : ℕ) : ZMod (p^d)) = ((p^j * y.val : ℕ) : ZMod (p^d)) ↔
      (↑(p^j : ℕ) : ZMod (p^d))*x = ↑(p^j : ℕ)*y := by
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [← z,ZMod.natCast_eq_natCast_iff]
  have aux (a b : ℕ) : p^j*a ≡ p^j*b [MOD p^d] ↔ a ≡ b [MOD p^k] := by
    rw [eq]
    exact ⟨Nat.ModEq.mul_left_cancel' (pow_ne_zero _ (NeZero.ne p)),
      Nat.ModEq.mul_left' _⟩
  exact aux _ _

omit [NeZero N] in
theorem order_difference [NeZero p] (hp : p.Prime) {x y : ZMod (p^d)}
    {j : Fin d} (ord : addOrderOf (x-y) = p^(j.val+1)) :
    x.val ≡ y.val [MOD p^j.rev.val] ∧ Digits.letter x j.rev ≠ Digits.letter y j.rev := by
  have lo := (order_mod x y (j:=j.val+1) (k:=j.rev.val)
    (by rw [Fin.val_rev];omega)).mp (dvd_of_eq ord)
  refine ⟨lo,fun bad => ?_⟩
  have hi : x.val ≡ y.val [MOD p^(j.rev.val+1)] := by
    unfold Digits.letter at bad
    unfold Nat.ModEq at lo ⊢
    rw [pow_succ,Nat.mod_mul,Nat.mod_mul,lo,bad]
  have h := (order_mod x y (j:=j.val) (k:=j.rev.val+1)
    (by rw [Fin.val_rev];omega)).mpr hi
  rw [ord,Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h
  omega

omit [NeZero N] in
theorem component_hit [NeZero p] (hp : p.Prime) (B : Finset (ZMod N))
    {x y : ZMod (p^d)} (ne : x ≠ y)
    (zero : Polynomial.aeval (root (addOrderOf (x-y))) (maskPoly B) = 0) :
    Digits.Hit (flip (positions p d B)) x y := by
  have div : addOrderOf (x-y) ∣ p^d := by
    simpa [ZMod.card] using (addOrderOf_dvd_card (x:=x-y))
  obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow hp).mp div
  cases k with
  | zero =>
    have h : (1:ℕ) • (x-y) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [e,pow_zero])
    rw [one_smul,sub_eq_zero] at h
    exact (ne h).elim
  | succ k =>
    let j : Fin d := ⟨k,hk⟩
    have mem : j ∈ positions p d B := by
      rw [mem_iff]
      rwa [e] at zero
    exact ⟨⟨j.rev,mem_flip.mpr (by simpa using mem)⟩,order_difference hp (j:=j) e⟩

end OrderFour
