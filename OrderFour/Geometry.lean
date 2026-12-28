import OrderFour.PrefixPhase

/- The alternative on intersections in the two-neighbour lemma
follows from complementary depths and two actual whole neighbours. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Rect
open Finset
variable {N p q a b : ℕ} {A B D : Finset (ZMod N)} {e : Bool}
variable {ι : Type*} {R T : ι → Finset (ZMod N)}

structure Depths (p q a b : ℕ) (R T : ι → Finset (ZMod N)) where
  l : ι → ℕ
  r : ι → ℕ
  left : ∀ i, l i ≤ a
  right : ∀ i, r i ≤ b
  rp : ∀ i, ∀ x ∈ R i, ∀ z ∈ R i, Same p (l i) x z
  rq : ∀ i, ∀ x ∈ R i, ∀ z ∈ R i, Same q (r i) x z
  cp : ∀ i, ∀ y ∈ T i, ∀ u ∈ T i, Same p (a-l i) y u
  cq : ∀ i, ∀ y ∈ T i, ∀ u ∈ T i, Same q (b-r i) y u

def WholeAt (p q i j : ℕ) (A D : Finset (ZMod N)) :=
  ∀ x ∈ D, ∀ z ∈ A, z ∈ D ↔ Same p i x z ∧ Same q j x z

def NeighbourAt (p q i j : ℕ) (R T : ι → Finset (ZMod N)) (D : Finset (ZMod N))
    (u : ZMod N) :=
  ∃ k, R k = D ∧ ∃ v ∈ T k, Same p i u v ∧ Same q j u v

variable [NeZero N] [Fintype ι]

theorem two_neighbours (eq : N=4*(p^a*q^b)) (h : Primes p q)
    (sp : Spectral A B) (part : Partition A B (twisted (shearPhase e)) R T)
    (d : Depths p q a b R T) (i : ι)
    (depth : ∀ j, d.l i + d.r i ≤ d.l j + d.r j)
    (parent : WholeAt p q (d.l i) (d.r i) A D) (inside : R i ⊆ D)
    (half : Saturated A B (twisted (shearPhase e)) (D \ R i) (T i))
    (odd : (D \ R i).card%2=1)
    (lp : ∀ u ∈ T i, NeighbourAt p q (a-d.l i-1) (b-d.r i) R T D u)
    (lq : ∀ u ∈ T i, NeighbourAt p q (a-d.l i) (b-d.r i-1) R T D u) :
    ∃ j, R j = D \ R i ∧ T j = T i := by
  have oddi : (R i).card%2=1 := by
    have same := Nat.mul_right_cancel (card_pos.mpr (part.sat i).nt)
      ((part.sat i).size.trans half.size.symm)
    rwa [same]
  refine part.neighbour (deformed sp eq e) i half odd ?_
  intro j u hui huj overlap
  obtain ⟨x,hx⟩ := overlap
  obtain ⟨hx',hxj⟩ := mem_inter.mp hx
  obtain ⟨hxD,hxn⟩ := mem_sdiff.mp hx'
  have ne : i ≠ j := fun t => hxn (t.symm ▸ hxj)
  have diff {k} (hk : R k=D) : k ≠ j := by
    intro ek
    obtain ⟨z,hz⟩ := (part.sat i).nr
    exact disjoint_left.mp (part.disjoint_on_column hui huj ne) hz
      (by rw [← ek,hk];exact inside hz)
  have aux (s t : ℕ) (w : NeighbourAt p q s t R T D u)
      (l : a ≤ max (d.l i) (d.l j)+s) (r : b ≤ max (d.r i) (d.r j)+t) :
      ∃ k, R k = D ∧ k ≠ j ∧ ∃ v ∈ T k, UpToSign (twisted (shearPhase e)) (D ∩ R j) u v := by
    obtain ⟨k,hk,v,hv,cp,cq⟩ := w
    refine ⟨k,hk,diff hk,v,hv,sign_on_grid eq h e ⟨x,mem_inter.mpr ⟨hxD,hxj⟩⟩ ?_⟩
    intro y hy z hz
    obtain ⟨yd,yj⟩ := mem_inter.mp hy
    obtain ⟨zd,zj⟩ := mem_inter.mp hz
    have both := (parent y yd z ((part.sat j).rows zj)).mp zd
    have lmax : Same p (max (d.l i) (d.l j)) y z := by
      rcases le_total (d.l i) (d.l j) with le|le
      · rw [max_eq_right le]; exact d.rp j y yj z zj
      · rw [max_eq_left le]; exact both.1
    have rmax : Same q (max (d.r i) (d.r j)) y z := by
      rcases le_total (d.r i) (d.r j) with le|le
      · rw [max_eq_right le]; exact d.rq j y yj z zj
      · rw [max_eq_left le]; exact both.2
    exact ⟨lmax.product cp l,rmax.product cq r⟩
  by_cases dl : d.l i < d.l j
  · exact Or.inr (aux _ _ (lp u hui) (by omega) (by omega))
  by_cases dr : d.r i < d.r j
  · exact Or.inr (aux _ _ (lq u hui) (by omega) (by omega))
  have sum := depth j
  have el : d.l i = d.l j := by omega
  have er : d.r i = d.r j := by omega
  left
  constructor
  · intro z hz
    apply (parent x hxD z ((part.sat j).rows hz)).mpr
    rw [el,er]
    exact ⟨d.rp j x hxj z hz,d.rq j x hxj z hz⟩
  · intro v hv
    apply (part.sat i).odd_full eq h sp oddi hui ((part.sat j).cols hv) (d.rp i) (d.rq i)
    · rw [el]
      exact d.cp j v hv u huj
    · rw [er]
      exact d.cq j v hv u huj

end OrderFour.Rect
