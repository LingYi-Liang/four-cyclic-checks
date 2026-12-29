import OrderFour.OverlapCycles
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

theorem Gap.no_drop (u : Plain A d) (v : Plain A e)
    (lt : addOrderOf ((4*q^b) • d)<addOrderOf ((4*q^b) • e)) : False := by
  obtain ⟨_,_,_,T,ts,t⟩ := g.both u
  obtain ⟨S,_,s,more⟩ := g.long v
  have fixed (x) (hx : x ∈ T) (z) (hz : z ∈ T) :
      phase (4*p^a) e x=phase (4*p^a) e z :=
    phase_iff.mpr (transfer_zero (g.q_height u v)
      (phase_iff.mp (t.constant g.pdvd hx hz)))
  have sm : (T ∩ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨xt,xs⟩ := mem_inter.mp hx
    obtain ⟨zt,zs⟩ := mem_inter.mp hz
    by_contra ne
    exact s.separate g.primes.right g.cq xs zs ne (fixed _ xt _ zt)
  have big : 1 < (T \ S).card := by
    have size := card_sdiff_add_card_inter T S
    rw [t.size] at size
    have := g.primes.odd
    omega
  obtain ⟨x,hx,z,hz,ne⟩ := one_lt_card.mp big
  obtain ⟨xt,xs⟩ := mem_sdiff.mp hx
  obtain ⟨zt,zs⟩ := mem_sdiff.mp hz
  obtain ⟨U,su,xu,m⟩ := more x (mem_sdiff.mpr ⟨ts xt,xs⟩)
  obtain ⟨V,sv,zv,n⟩ := more z (mem_sdiff.mpr ⟨ts zt,zs⟩)
  have drop (R : Finset (Cyclic p q a b)) (r : RingSet p R e) (i) (hi : i ∈ R)
      (j) (hj : j ∈ R) : phase (4*q^b) d i=phase (4*q^b) d j := by
    by_cases eq : i=j
    · rw [eq]
    apply phase_iff.mpr
    exact drop_step (a:=a) g.primes.left (by ring) lt (r.order i hi j hj eq)
  have dj : Disjoint U V := by
    apply disjoint_left.mpr
    intro y yu yv
    exact t.separate g.primes.left g.cp xt zt ne ((drop U m x xu y yu).trans (drop V n y yv z zv))
  have all (i) (hi : i ∈ U ∪ V) : phase (4*p^a) e i=phase (4*p^a) e z := by
    rcases mem_union.mp hi with y|y
    · exact (m.constant g.pdvd y xu).trans (fixed x xt z zt)
    · exact n.constant g.pdvd y zv
  have large := g.max_four v (union_subset (su.trans sdiff_subset) (sv.trans sdiff_subset))
    (fun i hi j hj => (all i hi).trans (all j hj).symm)
  rw [card_union_of_disjoint dj,m.size,n.size] at large
  have := g.primes.odd
  omega

theorem Gap.p_height (u : Plain A d) (v : Plain A e) :
    addOrderOf ((4*q^b) • d)=addOrderOf ((4*q^b) • e) :=
  le_antisymm (le_of_not_gt (g.no_drop v u)) (le_of_not_gt (g.no_drop u v))

end OrderFour.Small
