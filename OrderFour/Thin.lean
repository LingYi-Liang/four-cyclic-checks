import OrderFour.OmitAxis
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}

/-- No difference in A sees a full top-digit fibre in B on the q side. -/
def Thin (A B : Finset (Cyclic p q a b)) : Prop :=
  ∀ x ∈ A, ∀ z ∈ A, x ≠ z → ¬Complete q b B ((4*p^a) • (x-z))

omit [NeZero p] [NeZero q] in
theorem of_card (small : B.card<q) : Thin A B := by
  rintro _ _ _ _ _ ⟨_,_,full⟩
  exact small.not_ge full.bound

omit [NeZero p] [NeZero q] in
theorem erase_binary {N : ℕ} [NeZero N] (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (eq : N=4*p^a*q^b) {C : Finset (ZMod N)} {d : ZMod N}
    (zero : mask C d=0) (no : ¬ Complete q b C ((4*p^a) • d))
    (k : (p^a*q^b) • d=0) : mask C ((4*q^b) • d)=0 := by
  have d2 : 2 ∣ N := by rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have pd : p ∣ p^a*q^b := dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have dp : p ∣ N := by rw [eq,Nat.mul_assoc];exact dvd_mul_of_dvd_right pd _
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  have ns : (p^a*q^b) • (↑(N/2):ZMod N)≠0 := by
    intro e
    have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr e
    rw [step_order Nat.prime_two d2] at dv
    rw [Nat.odd_iff] at odd
    omega
  have cp : Nat.Coprime p (4*q^b) := (h.cp.symm.pow_right 2).mul_right (h.pq.pow_right b)
  refine from_period cp h.left (step_order h.left dp)
    (unsigned k (vanishing_step h.left dp pd) ns ?_)
  intro x
  simpa only [one_smul] using per_p h ha hb eq zero no x ⟨1,h.left.one_lt⟩

theorem Thin.bound (thin : Thin A B) (h : Primes p q) (ha : 0<a) (hb : 0<b)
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
    have zp := erase_binary h ha hb rfl (sp.symm.2.2 _ x.property _ z.property diff)
      (thin _ x.property _ z.property diff) k
    let r := (RingHom.fst (ZMod (2^2) × ZMod (p^a)) (ZMod (q^b))).comp c.toRingHom
    have hit := cofactor_hit (d:=a) h.left (by ring)
      ((RingHom.snd _ _).comp r) sp.symm.1 zp
    exact Digits.hit_ne T hit (congrArg Prod.snd e)
  have cap := Fintype.card_le_of_injective key inj
  rw [← sp.2.1]
  simpa only [Fintype.card_coe,Fintype.card_prod,Digits.Letters,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,T,card_flip, show (2:ℕ)^2=4 from rfl] using cap

omit [NeZero p] [NeZero q] in
theorem squeeze {N : ℕ} {C : Finset (ZMod N)} (h : Primes p q) (two : C.card%4=2)
    (cap : C.card ≤ 4 * p^(positions p a C).card) :
    C.card = 2 * p^(positions p a C).card := by
  let k := p^(positions p a C).card
  have pos : 0<k := pow_pos h.left.pos _
  have cop := h.cp.pow_right (positions p a C).card
  have even : 2 ∣ C.card := by omega
  obtain ⟨n,eq⟩ := cop.mul_dvd_of_dvd_of_dvd even (divides h.left a C)
  change C.card=2*k*n at eq
  change C.card≤4*k at cap
  change C.card=2*k
  have le : n ≤ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*k by omega)
    omega
  have ge : 0<n := by
    by_contra! h
    rw [show n=0 by omega,mul_zero] at eq
    omega
  rcases show n=1 ∨ n=2 by omega with e|e
  · rwa [e,mul_one] at eq
  · rw [e,show 2*k*2=4*k by ring] at eq
    omega

end OrderFour.Small
