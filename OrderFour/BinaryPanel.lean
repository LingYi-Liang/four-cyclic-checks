import OrderFour.Polarity
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool}

omit [NeZero N] in
theorem binary_fibre {g b : ZMod N → Bool}
    (same : ∀ x ∈ D, ∀ z ∈ D, g x=g z ↔ b x=b z)
    (j : Bool) : ∃ i, ∀ z ∈ D, g z=i ↔ b z=j := by
  by_cases ne : D.Nonempty
  · obtain ⟨x,hx⟩ := ne
    by_cases eq : b x=j
    · exact ⟨g x,fun z hz => (same z hz x hx).trans (by rw [eq])⟩
    · refine ⟨!(g x),fun z hz => ?_⟩
      have aux : ∀ i k l m j : Bool, (i=k ↔ l=m) → m≠j → (i=(!k) ↔ l=j) := by decide
      exact aux _ _ _ _ _ (same z hz x hx) eq
  · exact ⟨false,fun _ hz => (ne ⟨_,hz⟩).elim⟩

theorem Switch.split_eq (gate : Switch M A B e D W r t)
    (h : ByLow W t) {x z} (hx : x ∈ W) (hz : z ∈ W) :
    t x=t z ↔ bit x=bit z := by
  constructor
  · intro eq
    obtain ⟨y,hy⟩ := (gate.cols (!(t x))).nt
    obtain ⟨hy,v⟩ := mem_filter.mp hy
    have ne : t x ≠ t y := by rw [v];simp
    have a := h x hx y hy ne
    have b := h z hz y hy (by rw [← eq];exact ne)
    have aux : ∀ i j k : Bool, i≠k → j≠k → i=j := by decide
    exact aux _ _ _ a b
  · exact fun s => Classical.byContradiction fun d => h x hx z hz d s

theorem Switch.classify (gate : Switch M A B e D W r t) (h : ByLow W t)
    (j : Bool) : ∃ i, half W bit j=half W t i := by
  obtain ⟨i,hi⟩ := binary_fibre (fun _ hx _ hz => gate.split_eq h hx hz) j
  exact ⟨i,filter_congr (fun _ hz => (hi _ hz).symm)⟩

theorem same_high (eq : N=4*M) {x z : ZMod N} (low : bit x=bit z) :
    Selections.highBit x=Selections.highBit z ↔ colour eq x=colour eq z := by
  have h := bits_equal low
  unfold lowBit at h
  unfold Selections.highBit
  rw [decide_eq_decide]
  have v : (colour eq x).val=(colour eq z).val ↔ colour eq x=colour eq z := by
    refine ⟨fun he => ?_,fun he => congrArg ZMod.val he⟩
    rw [← ZMod.natCast_zmod_val (colour eq x),he,ZMod.natCast_zmod_val]
  rw [← v,colour_val,colour_val]
  omega

theorem Switch.half_rule (gate : Switch M A B e D W r t) (sp : Spectral A B)
    (eq : N=4*M) (odd : Odd M) (h : ByLow W t)
    {x z} (hx : x ∈ D) (hz : z ∈ D) (low : bit x=bit z) :
    r x=r z ↔ Selections.highBit x=Selections.highBit z := by
  rw [same_high eq low]
  refine ⟨fun he => ?_,gate.same_colour sp eq odd hx hz⟩
  obtain ⟨y,hy⟩ := (gate.cols true).nt
  obtain ⟨w,hw⟩ := (gate.cols false).nt
  obtain ⟨hy,v⟩ := mem_filter.mp hy
  obtain ⟨hw,u⟩ := mem_filter.mp hw
  have diff := h y hy w hw (by rw [v,u];decide)
  have k := (gate.rows (r z)).rank.compatible eq (mem_filter.mpr ⟨hx,he⟩)
    (mem_filter.mpr ⟨hz,rfl⟩) hy hw
  have l : (colour eq x).val%2 = (colour eq z).val%2 := by
    rw [colour_low,colour_low];exact bits_equal low
  have ny : (colour eq y).val%2 ≠ (colour eq w).val%2 := by
    rw [colour_low,colour_low]
    exact fun e => diff (by unfold bit;rw [e])
  have chk : ∀ x z y w : ZMod 4, x.val%2=z.val%2 → y.val%2≠w.val%2 →
      (x-z)*(y-w)=0 → x=z := by decide
  exact chk _ _ _ _ l ny (k (Or.inl l))

theorem Switch.panel (gate : Switch M A B e D W r t) (sp : Spectral A B)
    (eq : N=4*M) (odd : Odd M) (two : B.card%4=2) (h : ByLow W t) :
    Direct.Panel A B e D W := by
  obtain ⟨i,hi⟩ := gate.classify h true
  obtain ⟨j,hj⟩ := gate.classify h false
  have ht : Direct.oddCols W = half W t i := hi
  refine ⟨by rw [ht];exact gate.cols i,?_,?_,?_⟩
  · change Saturated _ _ _ _ (half W bit false)
    rw [hj];exact gate.cols j
  · intro y hy w hw
    exact sign_on_prefix eq odd e (gate.cols false).nr
      (fun x hx z hz => gate.sub x hx z hz y hy w hw)
  · intro a b
    have rule : ∀ x ∈ half D bit a, ∀ z ∈ half D bit a,
        r x=r z ↔ Selections.highBit x=Selections.highBit z := by
      intro x hx z hz
      obtain ⟨hx,u⟩ := mem_filter.mp hx
      obtain ⟨hz,v⟩ := mem_filter.mp hz
      exact gate.half_rule sp eq odd h hx hz (u.trans v.symm)
    obtain ⟨k,vk⟩ := binary_fibre rule b
    refine ⟨half D r k,filter_subset _ _,gate.rows _,by rw [ht];exact gate.odd two k i,?_⟩
    intro x hx ax
    rw [half,mem_filter,and_iff_right hx]
    exact vk _ (mem_filter.mpr ⟨hx,ax.symm⟩)

end OrderFour.Changes
