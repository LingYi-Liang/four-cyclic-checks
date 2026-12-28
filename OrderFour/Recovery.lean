import OrderFour.Colours
import OrderFour.Geometry

/- Combining the actual colour test, area and the depth comparison. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Rect
open Finset
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B C R T D : Finset (ZMod N)}

theorem two_direction_recovery (eq : N=4*M) (odd : Odd M) (sp : Spectral A B)
    (s : Saturated A B (twisted (shearPhase e)) R T)
    (hd : D ⊆ A) (sub : R ⊆ D) (size : D.card = 2*R.card)
    (rows : ∃ x ∈ R, ∃ z ∈ R, colour eq x ≠ colour eq z)
    (ann : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ T, ∀ w ∈ T, (M:ZMod N) ∣ (x-z)*(y-w)) :
    Saturated A B (twisted (shearPhase e)) (D \ R) T ∧
    ∃ V W, T = V ∪ W ∧ Disjoint V W ∧
      Saturated A B (twisted (shearPhase e)) D V ∧
      Saturated A B (twisted (shearPhase e)) D W := by
  obtain ⟨x,hx,z,hz,diff⟩ := rows
  obtain ⟨t,ht⟩ := s.nt
  let V := T.filter (fun y => colour eq t = colour eq y)
  let W := T.filter (fun y => ¬ colour eq t = colour eq y)
  have union : T = V ∪ W := (filter_union_filter_not_eq _ _).symm
  have dis : Disjoint V W := by
    rw [disjoint_left]
    exact fun _ hv hw => (mem_filter.mp hw).2 (mem_filter.mp hv).2
  have av : RankOne (twisted (shearPhase e)) D V := by
    apply constant_colour eq odd
    · intro y hy w hw
      exact (mem_filter.mp hy).2.symm.trans (mem_filter.mp hw).2
    · exact fun x h1 z h2 y hy w hw =>
        ann x h1 z h2 y (mem_filter.mp hy).1 w (mem_filter.mp hw).1
  have aw : RankOne (twisted (shearPhase e)) D W := by
    apply constant_colour eq odd
    · intro y hy w hw
      obtain ⟨hy,ny⟩ := mem_filter.mp hy
      obtain ⟨hw,nw⟩ := mem_filter.mp hw
      exact two_colours _ _ _ _ _ diff ny nw (s.rank.compatible eq hx hz ht hy)
        (s.rank.compatible eq hx hz ht hw) (s.rank.compatible eq hx hz hy hw)
    · exact fun x h1 z h2 y hy w hw =>
        ann x h1 z h2 y (mem_filter.mp hy).1 w (mem_filter.mp hw).1
  obtain ⟨v,w,c⟩ := recover (Pairing.signed sp eq e) s hd sub size union dis av aw
  exact ⟨c,V,W,union,dis,v,w⟩

variable {ι : Type*} [Fintype ι] {S U : ι → Finset (ZMod N)}

/-- The assumptions of Appendix A.3 for a two-colour half. No
complementary state or saturation of that state is an input. -/
theorem restore_state (eq : N=4*(p^a*q^b)) (h : Primes p q)
    (sp : Spectral A B) (part : Partition A B (twisted (shearPhase e)) S U)
    (d : Depths p q a b S U) (i : ι)
    (depth : ∀ j, d.l i + d.r i ≤ d.l j + d.r j)
    (parent : WholeAt p q (d.l i) (d.r i) A D) (inside : S i ⊆ D) (hd : D ⊆ A)
    (size : D.card = 2*(S i).card) (odd : (S i).card%2=1)
    (rows : ∃ x ∈ S i, ∃ z ∈ S i, colour eq x ≠ colour eq z)
    (lp : ∀ u ∈ U i, NeighbourAt p q (a-d.l i-1) (b-d.r i) S U D u)
    (lq : ∀ u ∈ U i, NeighbourAt p q (a-d.l i) (b-d.r i-1) S U D u) :
    (∃ j, S j = D \ S i ∧ U j = U i) ∧
    ∃ V W, U i = V ∪ W ∧ Disjoint V W ∧
      Saturated A B (twisted (shearPhase e)) D V ∧
      Saturated A B (twisted (shearPhase e)) D W := by
  have mo := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  obtain ⟨half,both⟩ := two_direction_recovery eq mo sp (part.sat i) hd inside size rows (by
    intro x hx z hz y hy w hw
    have r := (parent x hx z (hd hz)).mp hz
    rw [Nat.cast_mul]
    apply ((h.pq.pow a b).cast (R:=ZMod N)).mul_dvd
    · rw [Nat.cast_pow]
      exact r.1.product (d.cp i y hy w hw) (by omega)
    · rw [Nat.cast_pow]
      exact r.2.product (d.cq i y hy w hw) (by omega))
  have od : (D \ S i).card%2=1 := by rw [card_sdiff_of_subset inside];omega
  exact ⟨two_neighbours eq h sp part d i depth parent inside half od lp lq,both⟩

end OrderFour.Rect
