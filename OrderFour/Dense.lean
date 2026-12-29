import OrderFour.BelowTwice
set_option autoImplicit false
noncomputable section
namespace OrderFour.Dense
open Finset Tiling
variable {N p q a b : ℕ} [NeZero N] {A B : Finset (ZMod N)} {z : ZMod N}

theorem primary (hp : p.Prime) (sp : Spectral A B) (ne : z≠0)
    (order : addOrderOf z ∣ p^a) (big : N < B.card*p) : mask B z=0 := by
  obtain ⟨k,_,pow⟩ := (Nat.dvd_prime_pow hp).mp order
  by_contra bad
  let f : ↥A × Fin p → ZMod N := fun w => w.1.val+w.2.val • z
  have lim (x y : ↥A) (i j : Fin p) (eq : x.val+i.val • z=y.val+j.val • z)
      (lt : i<j) : False := by
    have l : 0<j.val-i.val := by omega
    have cp : Nat.Coprime p (j.val-i.val) := hp.coprime_iff_not_dvd.mpr fun dv => by
      have h := Nat.le_of_dvd l dv
      omega
    have t : x.val-y.val=(j.val-i.val) • z := by
      rw [sub_nsmul z (show i.val ≤ j.val by omega)]
      calc
        _ = (x.val+i.val • z)-y.val-i.val • z := by abel
        _ = _ := by rw [eq];abel
    have ord : addOrderOf (x.val-y.val)=addOrderOf z := by
      rw [t,addOrderOf_nsmul,pow,(cp.pow_left k).gcd_eq_one,Nat.div_one]
    have nz : x.val≠y.val := by
      intro e
      rw [e,sub_self,addOrderOf_zero] at ord
      have h := addOrderOf_nsmul_eq_zero z
      rw [← ord,one_smul] at h
      exact ne h
    have zero := (at_order B _).mp (sp.symm.2.2 _ x.property _ y.property nz)
    rw [ord] at zero
    exact bad ((at_order B z).mpr zero)
  have inj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    change x.val+i.val • z=y.val+j.val • z at eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact (lim x y i j eq lt).elim
    · subst j
      exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl
    · exact (lim y x j i eq.symm gt).elim
  have size := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,ZMod.card,sp.2.1] at size
  exact big.not_ge size

variable [NeZero p] [NeZero q] {A B : Finset (Cyclic p q a b)}

theorem hits (h : Primes p q) (sp : Spectral A B) (big : 4*p^a*q^b < B.card*p) :
    Hits h A B := by
  apply Strip.hits h _ sp.symm.1
  intro x hx y hy ne
  by_cases zp : (4*q^b) • (x-y) = 0
  case neg =>
    exact Or.inr (Or.inl (primary (a:=a) h.left sp zp
      (by rw [addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,
        show p^a*(4*q^b)=4*p^a*q^b by ring,nsmul_eq_mul,ZMod.natCast_self,zero_mul]) big))
  by_cases zq : (4*p^a) • (x-y) = 0
  case neg =>
    exact Or.inr (Or.inr (primary (a:=b) h.right sp zq
      (by rw [addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,
        mul_comm (q^b) (4*p^a),nsmul_eq_mul,ZMod.natCast_self,zero_mul])
      (big.trans_le (Nat.mul_le_mul_left _ h.lt.le))))
  have rem : (4:ℕ) • (x-y)=0 := by
    have pd : addOrderOf ((4:ℕ) • (x-y)) ∣ p^a := by
      rwa [addOrderOf_dvd_iff_nsmul_eq_zero,smul_comm,← mul_smul]
    have qd : addOrderOf ((4:ℕ) • (x-y)) ∣ q^b := by
      rwa [addOrderOf_dvd_iff_nsmul_eq_zero,smul_comm,← mul_smul]
    have d := Nat.dvd_gcd pd qd
    rwa [(h.pq.pow a b).gcd_eq_one,addOrderOf_dvd_iff_nsmul_eq_zero,one_smul] at d
  refine Or.inl (strip_constant (Nat.mul_assoc 4 _ _)
    ((h.cp.pow 2 a).mul_right (h.cq.pow 2 b)) sp.symm.1 (sp.symm.2.2 _ hx _ hy ne) ?_)
  intro s _ t _
  rw [nsmul_eq_mul,mul_left_comm,← nsmul_eq_mul (4:ℕ),rem,mul_zero]

theorem pair (h : Primes p q) (sp : Spectral A B) (two : B.card%4=2)
    (big : 4*p^a*q^b < B.card*p) : Conclusion h A B :=
  Small.results sp two (hits h sp big) (hits h sp.symm (by rw [sp.2.1];exact big))

end OrderFour.Dense
