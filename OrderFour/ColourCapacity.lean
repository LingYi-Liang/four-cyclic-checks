import OrderFour.CommonOrder
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}


variable {d e : Cyclic p q a b} {U V S T : Finset (Cyclic p q a b)}
variable (g : Gap A B)
include g

theorem Gap.same_p (u : Plain A d) (v : Plain B e) : (4*q^b) • (e*d)=0 := by
  obtain ⟨S,sub,s,_⟩ := g.long u
  obtain ⟨x,hx,z,hz,ne,c⟩ := colour_collision S (by rw [s.size];exact g.letters)
  have t : Plain B (x-z) := ⟨x,sub hx,z,sub hz,ne,c,rfl⟩
  have zero := killed g.qdvd (s.order _ hx _ hz ne)
  rw [mul_comm (x-z) d] at zero
  rw [mul_comm e d]
  exact transfer_zero (g.swap.p_height t v) zero

theorem Gap.p_nonzero (u : Plain A d) : (4*q^b) • d ≠ 0 := by
  obtain ⟨_,_,_,T,_,m⟩ := g.both u
  have big : 1<T.card := by rw [m.size];exact g.primes.left.one_lt
  obtain ⟨x,hx,z,hz,ne⟩ := one_lt_card.mp big
  intro zero
  exact not_killed g.primes.left g.cp (m.order _ hx _ hz ne)
    (by rw [acts,zero,smul_zero])

theorem Gap.physical_digit :
    ∃ key : Cyclic p q a b → Fin p, ∀ x ∈ A, ∀ z ∈ A, x ≠ z →
      paint x=paint z → key x ≠ key z := by
  obtain ⟨d,u⟩ := g.has
  have eq : 4*p^a*q^b=p^a*(4*q^b) := by ring
  obtain ⟨j,le,ord⟩ := depth g.primes.left eq d
  cases j with
  | zero =>
    have t := addOrderOf_nsmul_eq_zero ((4*q^b) • d)
    rw [ord,pow_zero,one_smul] at t
    exact (g.p_nonzero u t).elim
  | succ j =>
    let i : Fin a := ⟨j,le⟩
    let pr : Cyclic p q a b →+* ZMod (p^a) :=
      ZMod.castHom (show p^a ∣ 4*p^a*q^b by rw [eq];exact Nat.dvd_mul_right _ _) _
    let key := fun x => ((Digits.split p {i.rev} (pr x)).1 ⟨i.rev,mem_singleton_self _⟩)
    refine ⟨key,fun x hx z hz ne same => ?_⟩
    have v : Plain A (x-z) := ⟨x,hx,z,hz,ne,same,rfl⟩
    have e : addOrderOf (pr x-pr z) = p^(i.val+1) := by
      rw [← map_sub,← cofactor_order eq pr,g.p_height v u]
      exact ord
    have diff := (order_difference g.primes.left e).2
    intro hit
    have t := congrArg Fin.val hit
    simp only [key,Digits.split_letter] at t
    exact diff t

theorem Gap.colour_bound (sub : U ⊆ A) :
    U.card ≤ (U.image paint).card*p := by
  obtain ⟨key,test⟩ := g.physical_digit
  let f := fun x : ↥U =>
    ((⟨paint x.val,mem_image_of_mem _ x.property⟩ : ↥(U.image paint)),key x.val)
  have inj : Function.Injective f := by
    intro x z eq
    by_contra ne
    exact test x.val (sub x.property) z.val (sub z.property) (fun h => ne (Subtype.ext h))
      (congrArg (fun y => y.1.val) eq) (congrArg Prod.snd eq)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

end OrderFour.Small
