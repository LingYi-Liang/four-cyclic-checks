import OrderFour.Sector
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool}

theorem opposite_bit (gate : Switch M A B e D W r t)
    (h : ByLow W t) (y0 : ZMod N) : ∃ w ∈ W, bit w ≠ bit y0 := by
  obtain ⟨i,wi⟩ := gate.classify h (!(bit y0))
  obtain ⟨w,hw⟩ := (gate.cols i).nt
  rw [← wi] at hw
  obtain ⟨hw,b⟩ := mem_filter.mp hw
  exact ⟨w,hw,by rw [b];simp⟩

theorem Switch.four_corner (gate : Switch M A B e D W r t)
    (sp : Spectral A B) (eq : N=4*M)
    {x z y w} (hx : x ∈ D) (hz : z ∈ D) (hy : y ∈ W) (hw : w ∈ W)
    (diff : t y ≠ t w) :
    block (twisted (shearPhase e)) z w x y = if r x=r z then 1 else -1 := by
  have ff := Pairing.signed sp eq e
  split
  next same =>
    exact block_unit ff.row ((gate.rows (r z)).rank _ (mem_filter.mpr ⟨hx,same⟩) _
      (mem_filter.mpr ⟨hz,rfl⟩) y hy w hw)
  next ne =>
    have opposite := half_opposite ff (gate.rows (r x)) (filter_subset _ _) (halves_union diff)
      (halves_disjoint diff) (gate.cols _) (gate.cols _)
      (mem_filter.mpr ⟨hx,rfl⟩) (mem_sdiff.mpr ⟨hz,fun h => ne (mem_filter.mp h).2.symm⟩)
      (mem_filter.mpr ⟨hy,rfl⟩) (mem_filter.mpr ⟨hw,rfl⟩)
    let F := twisted (N:=N) (shearPhase e)
    unfold block
    rw [opposite]
    calc
      _ = -((F x w * star (F x w))*(F z w * star (F z w))) := by unfold F; ring
      _ = _ := by rw [show F x w*star (F x w)=1 from ff.row.unit _ _,
        show F z w*star (F z w)=1 from ff.row.unit _ _,one_mul]

theorem Switch.column_sum (gate : Switch M A B e D W r t)
    (sp : Spectral A B) (eq : N=4*M) (h : ByLow W t)
    {y w} (hy : y ∈ B) (hw : w ∈ W) (ne : bit y ≠ bit w)
    (z : ZMod N) (i : Bool) :
    ∑ x ∈ half D bit i, block (twisted (shearPhase e)) z w x y = 0 := by
  have h0 := gate.restricted sp eq h hy hw ne i
  let F := twisted (N:=N) (shearPhase e)
  calc
    _ = corr F (half D bit i) y w * (star (F z y) * F z w) := by
      rw [corr,sum_mul]
      exact sum_congr rfl fun x _ => by unfold block F;ring
    _ = 0 := by unfold F;rw [h0,zero_mul]

theorem Switch.double (gate : Switch M A B e D W r t)
    (sp : Spectral A B) (eq : N=4*M) (h : ByLow W t)
    {z w y} (hz : z ∈ D) (hw : w ∈ W) (hy : y ∈ B) (same : bit y=bit w)
    (i : Bool) :
    (∑ x ∈ half D bit i, block (twisted (shearPhase e)) z w x y) =
     2 * ∑ x ∈ (half D bit i).filter (fun x => r x=r z),
       block (twisted (shearPhase e)) z w x y := by
  obtain ⟨v,hv,ne⟩ := opposite_bit gate h w
  have tne : t v ≠ t w := fun ht => ne ((gate.split_eq h hv hw).mp ht)
  have f := (Pairing.signed sp eq e).row
  have zero := gate.column_sum sp eq h hy hv (by rw [same];exact ne.symm) z i
  let G := twisted (N:=N) (shearPhase e)
  let g1 := fun x => block G z w x y
  let g2 := fun x => block G z v x y
  have localEq (x) (hx : x ∈ half D bit i) :
      g1 x + g2 x = 2 * (if r x=r z then g1 x else 0) := by
    have v1 : g1 x = g2 x * (if r x=r z then 1 else -1) := by
      unfold g1 g2 G
      rw [block_shift f z w x y v,gate.four_corner sp eq (mem_filter.mp hx).1 hz hv hw tne]
    rw [v1]
    split <;> ring
  change (∑ x ∈ half D bit i, g1 x) =
    2*∑ x ∈ (half D bit i).filter (fun x => r x=r z),g1 x
  have t0 := sum_congr rfl localEq
  rw [sum_add_distrib,← mul_sum,← sum_filter] at t0
  have v0 : (∑ x ∈ half D bit i, g2 x)=0 := zero
  rwa [v0,add_zero] at t0

end OrderFour.Changes
