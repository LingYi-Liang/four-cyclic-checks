import OrderFour.Heights
import OrderFour.Colours
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}


variable {d e : Cyclic p q a b} {U V S T : Finset (Cyclic p q a b)}

abbrev paint {p q a b : ℕ} : Cyclic p q a b →+* ZMod 4 :=
  Rect.colour (Nat.mul_assoc _ _ _)

def Plain (A : Finset (Cyclic p q a b)) (d : Cyclic p q a b) :=
  ∃ x ∈ A, ∃ z ∈ A, x ≠ z ∧ paint x=paint z ∧ d=x-z

omit [NeZero p] [NeZero q] in
theorem colour_collision (U : Finset (Cyclic p q a b)) (n : 4<U.card) :
    ∃ x ∈ U, ∃ z ∈ U, x ≠ z ∧ paint x=paint z := by
  by_contra! no
  have inj : Function.Injective (fun x : ↥U => paint x.val) := by
    intro x z eq
    by_contra ne
    exact no x.val x.property z.val z.property (fun e => ne (Subtype.ext e)) eq
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,ZMod.card] at h
  omega

theorem Plain.odd (u : Plain A d) : (p^a*q^b) • d=0 := by
  obtain ⟨x,_,z,_,_,eq,rfl⟩ := u
  apply (cofactor_kernel (Nat.mul_assoc 4 _ _) paint _).mpr
  rw [map_sub,eq,sub_self]

/-- The putative sizes left between the two direct bounds. -/
structure Gap (A B : Finset (Cyclic p q a b)) : Prop where
  primes : Primes p q
  ha : 0<a
  hb : 0<b
  sp : Spectral A B
  two : B.card%4=2
  lower : p+q ≤ B.card
  upper : B.card < 2*q
  miss : ¬ p ∣ B.card

variable (g : Gap A B)
include g

theorem Gap.swap : Gap B A :=
  ⟨g.primes,g.ha,g.hb,g.sp.symm,by rw [g.sp.2.1];exact g.two,
    by rw [g.sp.2.1];exact g.lower,by rw [g.sp.2.1];exact g.upper,
    by rw [g.sp.2.1];exact g.miss⟩

theorem Gap.letters : 4<q := by
  have := g.primes.odd
  have := g.primes.lt
  have odd := Nat.coprime_two_left.mp g.primes.cq
  rw [Nat.odd_iff] at odd
  omega

theorem Gap.has : ∃ d, Plain A d := by
  have l := g.lower
  have eq := g.sp.2.1
  have := g.letters
  obtain ⟨x,hx,z,hz,ne,v⟩ := colour_collision A (by omega)
  exact ⟨_,x,hx,z,hz,ne,v,rfl⟩

theorem Gap.dp : p ∣ 4*p^a*q^b := dvd_mul_of_dvd_left
  (dvd_mul_of_dvd_right (dvd_pow_self _ g.ha.ne') _) _

theorem Gap.dq : q ∣ 4*p^a*q^b := dvd_mul_of_dvd_right (dvd_pow_self _ g.hb.ne') _

theorem Gap.long (u : Plain A d) :
    ∃ S ⊆ B, RingSet q S d ∧ ∀ x ∈ B \ S, ∃ T ⊆ B \ S, x ∈ T ∧ RingSet p T d := by
  have z : mask B d=0 := by
    obtain ⟨x,hx,y,hy,ne,_,rfl⟩ := u
    exact g.sp.symm.2.2 _ hx _ hy ne
  have cycle : Cycle q B d := by
    by_contra no
    have vanish := mono_p g.primes g.ha g.hb rfl z no u.odd
    exact g.miss (pure_divides (a:=a) g.primes.left (by ring) g.sp.symm.1 vanish)
  obtain ⟨S,sub,full,zero⟩ := cycle.extract g.primes.right g.dq z
  have small : (B \ S).card<q := by
    rw [card_sdiff_of_subset sub,full.size]
    have := g.upper
    omega
  have periodic := odd_period g.primes g.ha g.hb rfl zero small u.odd
  exact ⟨S,sub,full,fun x hx => through g.primes.left g.dp x hx periodic⟩

theorem Gap.both (u : Plain A d) :
    ∃ S ⊆ B, RingSet q S d ∧ ∃ T ⊆ B, RingSet p T d := by
  obtain ⟨S,sub,full,rest⟩ := g.long u
  have non : (B \ S).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset sub,full.size]
    have := g.lower
    have := g.primes.left.pos
    omega
  obtain ⟨x,hx⟩ := non
  obtain ⟨T,t,_,m⟩ := rest x hx
  exact ⟨S,sub,full,T,t.trans sdiff_subset,m⟩

end OrderFour.Small
