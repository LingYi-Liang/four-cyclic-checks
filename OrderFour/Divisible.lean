import OrderFour.ResidualCycle
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}

theorem colour_bound (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (sp : Spectral A B) (two : B.card%4=2) (small : B.card < 2*q)
    (dv : p ∣ B.card) : B.card ≤ 4 * p^(positions p a B).card := by
  let c := h.coords a b
  let T := flip (positions p a B)
  let key := fun x : ↥A => ((c x.val).1.1,(Digits.split p T (c x.val).1.2).1)
  have inj : Function.Injective key := by
    intro x z e
    by_contra ne
    have diff : x.val ≠ z.val := fun v => ne (Subtype.ext v)
    have k : (p^a*q^b) • (x.val-z.val)=0 := by
      let r := (RingHom.fst (ZMod (2^2) × ZMod (p^a)) (ZMod (q^b))).comp c.toRingHom
      apply (cofactor_kernel (m:=4) (Nat.mul_assoc _ _ _) ((RingHom.fst _ _).comp r) _).mpr
      rw [map_sub,sub_eq_zero]
      have ee := congrArg Prod.fst e
      exact ee
    have zp := mono_p h ha hb rfl (sp.symm.2.2 _ x.property _ z.property diff)
      (no_residual h ha hb rfl (sp.symm.2.2 _ x.property _ z.property diff)
        (by omega) small dv k) k
    let r := (RingHom.fst (ZMod (2^2) × ZMod (p^a)) (ZMod (q^b))).comp c.toRingHom
    have hit := cofactor_hit (d:=a) h.left (by ring)
      ((RingHom.snd _ _).comp r) sp.symm.1 zp
    exact Digits.hit_ne T hit (congrArg Prod.snd e)
  have cap := Fintype.card_le_of_injective key inj
  rw [← sp.2.1]
  simpa only [Fintype.card_coe,Fintype.card_prod,Digits.Letters,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,T,card_flip, show (2:ℕ)^2=4 from rfl] using cap

theorem divisible_hits (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (sp : Spectral A B) (two : B.card%4=2) (small : B.card < 2*q)
    (dv : p ∣ B.card) : Hits h A B := by
  have size := squeeze h two (colour_bound h ha hb sp two small dv)
  have cap : B.card < p^(positions p a B).card * p := by
    rw [size,mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_left h.odd (pow_pos h.left.pos _)
  apply Strip.hits h _ sp.symm.1
  intro x hx y hy ne
  rcases under_twice h ha hb rfl (sp.symm.2.2 _ hx _ hy ne) (by omega) small with bin|full
  · exact Or.inl bin
  · exact Or.inr (Or.inl (full.zero h.left cap))


theorem divisible (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (sp : Spectral A B) (two : B.card%4=2) (small : B.card < 2*q)
    (dv : p ∣ B.card) : Conclusion h A B :=
  results sp two (divisible_hits h ha hb sp two small dv)
    (divisible_hits h ha hb sp.symm (by rw [sp.2.1];exact two) (sp.2.1.trans_lt small)
      (by rw [sp.2.1];exact dv))

end OrderFour.Small
