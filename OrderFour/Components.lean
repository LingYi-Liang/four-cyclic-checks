import OrderFour.Character
import OrderFour.Endpoint

/- Stripping off the other two factors by integer multiplication.
The resulting sufficient condition is formulated without masks
of digit positions or a target tiling. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour
open Tiling OrderFour.Pure Finset
variable {N m c p q a b : ℕ}

theorem cofactor_kernel [NeZero N] (eq : N = m*c) (r : ZMod N →+* ZMod m)
    (d : ZMod N) : c • d = 0 ↔ r d = 0 := by
  have cn : c ≠ 0 := fun hc => NeZero.ne N (by rw [eq,hc,mul_zero])
  obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective d
  rw [map_natCast,nsmul_eq_mul,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff,eq,mul_comm c i]
  exact Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero cn)

theorem cofactor_order [NeZero N] (eq : N = m*c) (r : ZMod N →+* ZMod m)
    (d : ZMod N) : addOrderOf (c • d) = addOrderOf (r d) := by
  have test (n : ℕ) : addOrderOf (c • d) ∣ n ↔ addOrderOf (r d) ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,addOrderOf_dvd_iff_nsmul_eq_zero,
      ← map_nsmul,smul_comm,cofactor_kernel eq r]
  exact Nat.dvd_antisymm ((test _).mpr dvd_rfl) ((test _).mp dvd_rfl)

theorem cofactor_hit {d : ℕ} [NeZero N] [NeZero p] (hp : p.Prime)
    (eq : N = p^d*c) (r : ZMod N →+* ZMod (p^d))
    {B : Finset (ZMod N)} (hb : B.Nonempty) {x y : ZMod N}
    (zero : mask B (c • (x-y)) = 0) :
    Digits.Hit (flip (positions p d B)) (r x) (r y) := by
  have ne : r x ≠ r y := by
    intro e
    have z := (cofactor_kernel eq r (x-y)).mpr (by rw [map_sub,e,sub_self])
    have n : (B.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hb).ne'
    simp [z,mask,AddChar.map_zero_eq_one,n] at zero
  apply component_hit hp B ne
  rw [← map_sub,← cofactor_order eq r]
  exact (at_order B _).mp zero

variable [NeZero p] [NeZero q]
variable {h : Primes p q} {A B : Finset (Cyclic p q a b)}

def Strip (A B : Finset (Cyclic p q a b)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    mask B ((p^a*q^b) • (x-y)) = 0 ∨
    mask B ((4*q^b) • (x-y)) = 0 ∨
    mask B ((4*p^a) • (x-y)) = 0

theorem Strip.hits (h : Primes p q) (s : Strip A B) (hb : B.Nonempty) : Hits h A B := by
  let r := (RingHom.fst (ZMod (2^2) × ZMod (p^a)) (ZMod (q^b))).comp (h.coords a b).toRingHom
  intro x hx y hy ne
  rcases s x hx y hy ne with e|e|e
  · exact Or.inl (cofactor_hit (d:=2) Nat.prime_two (Nat.mul_assoc 4 (p^a) (q^b))
        ((RingHom.fst _ _).comp r) hb e)
  · exact Or.inr (Or.inl (cofactor_hit (d:=a) h.left (by ring)
        ((RingHom.snd _ _).comp r) hb e))
  · exact Or.inr (Or.inr (cofactor_hit (d:=b) h.right (Nat.mul_comm _ _)
        ((RingHom.snd _ _).comp (h.coords a b).toRingHom) hb e))

/-- A two-term cancellation is preserved by every odd power. -/
theorem two_terms [NeZero N] {B : Finset (ZMod N)} (two : B.card = 2)
    {x : ZMod N} (van : mask B x = 0) {c : ℕ} (odd : Odd c) : mask B (c • x) = 0 := by
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp two
  simp only [mask,sum_insert (notMem_singleton.mpr ne),sum_singleton] at van ⊢
  have f (z : ZMod N) : ZMod.stdAddChar (z*(c • x)) = ZMod.stdAddChar (z*x)^c := by
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,nsmul_eq_mul,mul_left_comm z]
  rw [f u,f v,eq_neg_of_add_eq_zero_left van,odd.neg_pow,neg_add_cancel]

theorem size_two_hit (h : Primes p q) (sp : Spectral A B) (two : B.card = 2) :
    Hits h A B := by
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  have hit : Strip A B := fun x hx y hy ne =>
    Or.inl (two_terms two (sp.symm.2.2 x hx y hy ne) odd)
  exact hit.hits h sp.symm.1

theorem size_two (h : Primes p q) (sp : Spectral A B) (two : B.card = 2) :
    Conclusion h A B := by
  have u := size_two_hit h sp two
  have v := size_two_hit h sp.symm (sp.2.1.trans two)
  obtain ⟨l,m,n⟩ := u.valuations sp
  obtain ⟨i,j,k⟩ := u.mirror sp
  exact ⟨u.dvd sp,u.exponents sp (by omega),l.symm,m.symm,n.symm,i,j,k,u,v,u.tiles sp⟩

end OrderFour
