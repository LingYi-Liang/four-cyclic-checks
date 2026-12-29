import OrderFour.ShortSums
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}

/-- None of these character lists contains a q-cycle. The list
itself is checked, not just its projection onto the q-coordinate. -/
def Free (A B : Finset (Cyclic p q a b)) :=
  ∀ x ∈ A, ∀ z ∈ A, x ≠ z → ¬Cycle q B (x-z)

theorem Free.bound (thin : Free A B) (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (sp : Spectral A B) : B.card ≤ 4 * p^(positions p a B).card := by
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
      (thin _ x.property _ z.property diff) k
    let r := (RingHom.fst (ZMod (2^2) × ZMod (p^a)) (ZMod (q^b))).comp c.toRingHom
    have hit := cofactor_hit (d:=a) h.left (by ring)
      ((RingHom.snd _ _).comp r) sp.symm.1 zp
    exact Digits.hit_ne T hit (congrArg Prod.snd e)
  have cap := Fintype.card_le_of_injective key inj
  rw [← sp.2.1]
  simpa only [Fintype.card_coe,Fintype.card_prod,Digits.Letters,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,T,card_flip, show (2:ℕ)^2=4 from rfl] using cap

theorem Free.hits (thin : Free A B) (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (sp : Spectral A B) (two : B.card%4=2) : Hits h A B := by
  have size := squeeze h two (thin.bound h ha hb sp)
  have cap : B.card < p^(positions p a B).card * p := by
    rw [size,mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_left h.odd (pow_pos h.left.pos _)
  apply Strip.hits h _ sp.symm.1
  intro x hx y hy ne
  rcases bin_or_full h ha hb rfl (sp.symm.2.2 _ hx _ hy ne) (thin _ hx _ hy ne) with bin|full
  · exact Or.inl bin
  · exact Or.inr (Or.inl (full.zero h.left cap))


theorem sum_hits (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (sp : Spectral A B) (two : B.card%4=2) (small : B.card < p+q) : Hits h A B := by
  have free : Free A B := fun _ hx _ hy ne =>
    no_cycle h ha hb rfl (sp.symm.2.2 _ hx _ hy ne) (by omega) small
  exact free.hits h ha hb sp two

theorem below_sum (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (sp : Spectral A B) (two : B.card%4=2) (small : B.card < p+q) : Conclusion h A B :=
  results sp two (sum_hits h ha hb sp two small)
    (sum_hits h ha hb sp.symm (by rw [sp.2.1];exact two) (sp.2.1.trans_lt small))

theorem below_sum_common (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (two : B.card%4=2) (small : B.card < p+q) : ∀ X, Spectral X B → Tiles X (canonical h B) :=
  fun _ sp => (sum_hits h ha hb sp two small).tiles sp

theorem below_sum_periodic (h : Primes p q) (ha : 0<a) (hb : 0<b) (two : B.card%4=2)
    (small : B.card < p+q) {Ω : Set ℝ} (hm : MeasurableSet Ω) (bound : Bornology.IsBounded Ω)
    (mu : MeasureTheory.volume Ω = 1)
    (orth : OrderFour.Line.Orthogonal Ω (OrderFour.Line.frequencies (1/B.card) B)) :
    OrderFour.Line.Tiling Ω (OrderFour.Line.translates (1/B.card) (canonical h B)) := by
  have hp : (0:ℝ) < B.card := by exact_mod_cast (show 0 < B.card by omega)
  exact OrderFour.Line.of_common hm bound mu (by positivity) (one_div_mul_cancel hp.ne') orth
    (below_sum_common h ha hb two small)

end OrderFour.Small
