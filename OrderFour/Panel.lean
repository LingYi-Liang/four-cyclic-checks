import OrderFour.BlockCommute
import OrderFour.Geometry
set_option autoImplicit false
noncomputable section
namespace OrderFour.Direct
open Finset Rect Filtering
open scoped Classical
variable {N M : ℕ} [NeZero N]
variable {A B D R W T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ} {e : Bool}
open Reduction

/-- One full binary change of high type. On any fixed low row
digit the two halves separate the high row digit. -/
structure Panel (A B : Finset (ZMod N)) (e : Bool) (D W : Finset (ZMod N)) : Prop where
  high : Saturated A B (twisted (shearPhase e)) D (oddCols W)
  low : Saturated A B (twisted (shearPhase e)) D (W.filter fun w => bit w=false)
  phase : ∀ y ∈ W, ∀ u ∈ W, UpToSign (twisted (shearPhase e)) D y u
  half : ∀ i j : Bool, ∃ R, R ⊆ D ∧
    Saturated A B (twisted (shearPhase e)) R W ∧ Odd (R.card*(oddCols W).card) ∧
    ∀ z ∈ D, i=bit z → (z ∈ R ↔ Selections.highBit z=j)

def patch (F : ZMod N → ZMod N → ℂ) (D W : Finset (ZMod N)) (x y : ZMod N) : ℂ :=
  if x ∈ D ∧ y ∈ W then F x y else 0

omit [NeZero N] in
theorem part_sum (F : ZMod N → ZMod N → ℂ) (D W : Finset (ZMod N)) (x z : ZMod N)
    (wb : W ⊆ B) (xd : x ∈ D) :
    (∑ w ∈ B, patch F D W x w * star (F z w)) = ∑ w ∈ W, F x w * star (F z w) := by
  have he : W = B.filter (fun w => w ∈ W) := by rw [filter_mem_eq_inter,inter_eq_right.mpr wb]
  symm
  calc
    _ = ∑ w ∈ B, if w ∈ W then F x w * star (F z w) else 0 := by
      rw [← sum_filter,← he]
    _ = _ := sum_congr rfl fun w _ => by simp [patch,xd,ite_mul]

theorem Panel.colOff (p : Panel A B e D W) (f : Pairing A B (twisted (shearPhase e)))
    {y z} (hz : z ∈ B) (ne : bit y ≠ bit z) :
    (∑ x ∈ A, patch (twisted (shearPhase e)) D W x y * star (twisted (shearPhase e) x z)) = 0 := by
  by_cases h : y ∈ W
  · have eq : (∑ x ∈ A, patch (twisted (shearPhase e)) D W x y *
        star (twisted (shearPhase e) x z)) = corr (twisted (shearPhase e)) D y z := by
      have d : A.filter (fun x => x ∈ D) = D := by
        rw [filter_mem_eq_inter,inter_eq_right.mpr p.high.rows]
      unfold corr
      conv => rhs; rw [← d,sum_filter]
      exact sum_congr rfl fun x _ => by simp [patch,h,ite_mul]
    rw [eq]
    have aux : corr (twisted (shearPhase e)) D z y = 0 := by
      cases t : bit y with
      | false => exact p.low.outside f.row (mem_filter.mpr ⟨h,t⟩) hz (fun g => ne (t.trans (mem_filter.mp g).2.symm))
      | true => exact p.high.outside f.row (mem_filter.mpr ⟨h,t⟩) hz (fun g => ne (t.trans (mem_filter.mp g).2.symm))
    rw [← star_zero (R:=ℂ),← aux]
    unfold corr
    rw [star_sum]
    exact sum_congr rfl fun _ _ => by rw [star_mul,star_star]
  · simp [patch,h]

theorem Panel.rowOff (p : Panel A B e D W) (f : Pairing A B (twisted (shearPhase e)))
    {x z} (hz : z ∈ A) (ne : Selections.highBit x ≠ Selections.highBit z) (same : bit x=bit z) :
    (∑ y ∈ B, patch (twisted (shearPhase e)) D W x y * star (twisted (shearPhase e) z y)) = 0 := by
  by_cases h : x ∈ D
  · obtain ⟨R,sub,s,_,rule⟩ := p.half (bit x) (Selections.highBit x)
    have xx := (rule x h rfl).mpr rfl
    have no : z ∉ R := fun ze => ne (((rule z (sub ze) same).mp ze).symm)
    rw [part_sum _ _ _ _ _ s.cols h]
    have aux := (s.reverse f).outside f.col xx hz no
    rw [← star_zero (R:=ℂ),← aux]
    unfold corr
    rw [star_sum]
    exact sum_congr rfl fun _ _ => by rw [star_mul,star_star]
  · simp [patch,h]

theorem Panel.read (p : Panel A B e D W) (eq : N=4*M) (sp : Spectral A B)
    {x y} (hx : x ∈ A) (hy : y ∈ W) :
    projected B (D.filter (fun z => Selections.highBit z=true)) x y =
      if x ∈ D then reduce (entry false x y) else 0 := by
  obtain ⟨R,sub,s,odd,rule⟩ := p.half (bit x) true
  rw [← local_sum eq sp hx y p.high.rows sub rule]
  exact local_mask eq sp s p.high sub p.phase odd hx hy

end OrderFour.Direct
