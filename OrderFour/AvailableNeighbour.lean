import OrderFour.TwoExchanges
set_option autoImplicit false
noncomputable section
namespace OrderFour.Rect
open Finset
variable {N p q a b : ℕ} {A B D : Finset (ZMod N)} {e : Bool}
variable {ι : Type*} {R T : ι → Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

/-- For each row, a saturated whole direction supported on the
columns of a state at the same depth. This may be an output of
an available restoration, even before executing it. -/
def AvailableNeighbour (p q i j : ℕ) (A B D : Finset (ZMod N)) (F : ZMod N → ZMod N → ℂ)
    (R T : ι → Finset (ZMod N)) (dep : Depths p q a b R T) (z : ι) (u : ZMod N) :=
  ∀ x ∈ D, ∃ k, x ∈ R k ∧ dep.l k=dep.l z ∧ dep.r k=dep.r z ∧
    ∃ V ⊆ T k, Saturated A B F D V ∧ ∃ v ∈ V, Same p i u v ∧ Same q j u v

variable [Fintype ι]

theorem Partition.available (p : Partition A B F R T) (f : Flat A B F) (i : ι)
    (half : Saturated A B F (D \ R i) (T i)) (odd : (D \ R i).card%2=1)
    (geometry : ∀ j, ∀ u ∈ T i, u ∈ T j → ((D \ R i) ∩ R j).Nonempty →
      (R j ⊆ D ∧ T j ⊆ T i) ∨
      ∃ V, Saturated A B F D V ∧ Disjoint V (T j) ∧ ∃ v ∈ V, UpToSign F (D ∩ R j) u v) :
    ∃ j, R j = D \ R i ∧ T j = T i := by
  obtain ⟨u,hu⟩ := half.nt
  obtain ⟨j,hj,hodd⟩ := p.odd_overlap half.rows odd (half.cols hu)
  have ne : ((D \ R i) ∩ R j).Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  obtain ⟨hd,hout⟩ := mem_sdiff.mp h1
  have diff : i ≠ j := by intro eq; exact hout (eq.symm ▸ h2)
  have dis := p.disjoint_on_column hu hj diff
  have eq : (D \ R i) ∩ R j = D ∩ R j := by
    ext z
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,fun h' => disjoint_left.mp dis h' h.2⟩,h.2⟩⟩
  rcases geometry j u hu hj ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hd,hout⟩,h2⟩⟩ with ⟨r,s⟩|⟨k,hk,d,v,hv,sg⟩
  · refine ⟨j,same_area half (p.sat j) ?_ s⟩
    intro z hz
    exact mem_sdiff.mpr ⟨r hz,fun h => disjoint_left.mp dis h hz⟩
  · have z := hk.disjoint (p.sat j) f d hv hj
    have ev := sign_even sg z
    rw [eq] at hodd
    omega


variable [NeZero N]

theorem available_neighbours (eq : N=4*(p^a*q^b)) (h : Primes p q)
    (sp : Spectral A B) (part : Partition A B (twisted (shearPhase e)) R T)
    (d : Depths p q a b R T) (i : ι)
    (depth : ∀ j, d.l i + d.r i ≤ d.l j + d.r j)
    (parent : WholeAt p q (d.l i) (d.r i) A D)
    (half : Saturated A B (twisted (shearPhase e)) (D \ R i) (T i))
    (odd : (D \ R i).card%2=1)
    (lp : ∀ u ∈ T i, AvailableNeighbour p q (a-d.l i-1) (b-d.r i) A B D (twisted (shearPhase e)) R T d i u)
    (lq : ∀ u ∈ T i, AvailableNeighbour p q (a-d.l i) (b-d.r i-1) A B D (twisted (shearPhase e)) R T d i u) :
    ∃ j, R j = D \ R i ∧ T j = T i := by
  have oddi : (R i).card%2=1 := by
    have same := Nat.mul_right_cancel (card_pos.mpr (part.sat i).nt)
      ((part.sat i).size.trans half.size.symm)
    rwa [same]
  refine part.available (deformed sp eq e) i half odd ?_
  intro j u hui huj overlap
  obtain ⟨x,hx⟩ := overlap
  obtain ⟨hx',hxj⟩ := mem_inter.mp hx
  have hxD := (mem_sdiff.mp hx').1
  have aux (deep : d.l i<d.l j ∨ d.r i<d.r j) (s t : ℕ) (w : AvailableNeighbour p q s t A B D (twisted (shearPhase e)) R T d i u)
      (l : a ≤ max (d.l i) (d.l j)+s) (r : b ≤ max (d.r i) (d.r j)+t) :
      ∃ V, Saturated A B (twisted (shearPhase e)) D V ∧ Disjoint V (T j) ∧
        ∃ v ∈ V, UpToSign (twisted (shearPhase e)) (D ∩ R j) u v := by
    obtain ⟨k,hk,l0,r0,V,sub,sat,v,hv,cp,cq⟩ := w x hxD
    have diff : k ≠ j := by intro a;subst k;omega
    have dis := (part.disjoint_on_row hk hxj diff).mono_left sub
    refine ⟨V,sat,dis,v,hv,sign_on_grid eq h e ⟨x,mem_inter.mpr ⟨hxD,hxj⟩⟩ ?_⟩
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
  · exact Or.inr (aux (Or.inl dl) _ _ (lp u hui) (by omega) (by omega))
  by_cases dr : d.r i < d.r j
  · exact Or.inr (aux (Or.inr dr) _ _ (lq u hui) (by omega) (by omega))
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
