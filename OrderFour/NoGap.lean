import OrderFour.ColourCapacity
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

theorem Gap.impossible : False := by
  obtain ⟨d,u⟩ := g.has
  obtain ⟨S,ss,s,T,tt,t⟩ := g.both u
  have same (x) (hx : x ∈ B) (z) (hz : z ∈ B) (h : paint x=paint z) :
      phase (4*q^b) d x = phase (4*q^b) d z := by
    by_cases e : x=z
    · rw [e]
    exact phase_iff.mpr (g.same_p u ⟨x,hx,z,hz,e,h,rfl⟩)
  have inj : Set.InjOn paint (↑T : Set (Cyclic p q a b)) := by
    intro x hx z hz eq
    by_contra ne
    exact t.separate g.primes.left g.cp hx hz ne (same _ (tt hx) _ (tt hz) eq)
  have small : (S.image paint ∩ T.image paint).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨si,ti⟩ := mem_inter.mp hi
    obtain ⟨sj,tj⟩ := mem_inter.mp hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ti
    obtain ⟨z,hz,rfl⟩ := mem_image.mp tj
    obtain ⟨y,hy,e⟩ := mem_image.mp si
    obtain ⟨w,hw,f⟩ := mem_image.mp sj
    have e1 := same _ (ss hy) _ (tt hx) e
    have e2 := same _ (ss hw) _ (tt hz) f
    have eq := e1.symm.trans ((s.constant g.qdvd hy hw).trans e2)
    by_contra ne
    exact t.separate g.primes.left g.cp hx hz (fun h => ne (congrArg paint h)) eq
  have total := card_union_add_card_inter (S.image paint) (T.image paint)
  have max := card_le_univ (S.image paint ∪ T.image paint)
  rw [ZMod.card] at max
  rw [card_image_of_injOn inj,t.size] at total
  have size := g.swap.colour_bound ss
  rw [s.size] at size
  have bound : (S.image paint).card ≤ 2 := by have := g.three;omega
  have l := g.lower
  have r := g.upper
  have m := g.two
  have := g.three
  have le := Nat.mul_le_mul_right p bound
  have odd := Nat.coprime_two_left.mp g.primes.cq
  rw [Nat.odd_iff] at odd
  omega

end OrderFour.Small
