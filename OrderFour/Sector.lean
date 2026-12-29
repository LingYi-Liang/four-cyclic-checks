import OrderFour.BinaryPanel
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool}

theorem Switch.actual_column (gate : Switch M A B e D W r t)
    (sep : ByLow W t) (i : Bool) :
    Saturated A B (fun x y => ZMod.stdAddChar (x*y)) D (half W t i) := by
  have f := gate.cols i
  refine ⟨f.rows,f.cols,f.nr,f.nt,?_,f.size⟩
  intro x hx z hz y hy w hw
  have h := f.rank x hx z hz y hy w hw
  obtain ⟨hy0,u⟩ := mem_filter.mp hy
  obtain ⟨hw0,v⟩ := mem_filter.mp hw
  have low := bits_equal ((gate.split_eq sep hy0 hw0).mp (u.trans v.symm))
  have zero := (cross_eq e (Or.inr low)).mp h
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,
    ZMod.injective_stdAddChar.eq_iff,← sub_eq_zero,
    show x*y+z*w-(x*w+z*y)=(x-z)*(y-w) by ring,zero]

theorem Switch.restricted (gate : Switch M A B e D W r t)
    (sp : Spectral A B) (eq : N=4*M) (sep : ByLow W t)
    {y w} (hy : y ∈ B) (hw : w ∈ W) (ne : bit y ≠ bit w) (i : Bool) :
    corr (twisted (shearPhase e)) (half D bit i) y w = 0 := by
  have zero : mask D (y-w) = 0 := by
    have no : y ∉ half W t (t w) := by
      intro yes
      obtain ⟨y1,y2⟩ := mem_filter.mp yes
      exact ne ((gate.split_eq sep y1 hw).mp y2)
    have v := (gate.actual_column sep (t w)).outside (actual sp)
      (mem_filter.mpr ⟨hw,rfl⟩) hy no
    unfold corr at v
    have swap (x : ZMod N) :
        ZMod.stdAddChar (x*y)*star (ZMod.stdAddChar (x*w)) = ZMod.stdAddChar (x*(y-w)) := by
      rw [star_char,← AddChar.map_add_eq_mul,mul_sub,sub_eq_add_neg]
    simpa only [swap,mask] using v
  have n : lowBit y ≠ lowBit w := fun h => ne (by unfold bit;rw [h])
  let j : ℕ := if i then 1 else 0
  have cut : half D bit i = D.filter fun x => lowBit x=j := by
    apply filter_congr
    intro x _
    have u : lowBit x < 2 := Nat.mod_lt _ (by decide)
    cases i <;> simp [bit,j]
    omega
  have h := separate eq n zero j
  let b := shearPhase e j (lowBit y) * star (shearPhase e j (lowBit w))
  rw [cut,← zero_mul b,← h,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  unfold twisted b
  rw [(mem_filter.mp hx).2,star_mul,star_char,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring

def block (F : ZMod N → ZMod N → ℂ) (x0 y0 x y : ZMod N) :=
  F x y * star (F x0 y) * star (F x y0) * F x0 y0

omit [NeZero N] in
theorem block_swap (sym : ∀ x y, F x y = F y x) (x0 y0 x y) :
    block F x0 y0 x y = block F y0 x0 y x := by
  unfold block
  rw [sym x y,sym x0 y,sym x y0,sym x0 y0]
  ring

omit [NeZero N] in
theorem block_shift (f : Flat A B F) (x0 y0 x y w) :
    block F x0 y0 x y = block F x0 w x y * block F x0 y0 x w := by
  unfold block
  symm
  calc
    _ = (F x y * star (F x0 y) * star (F x y0) * F x0 y0) *
        (F x w * star (F x w)) * (F x0 w * star (F x0 w)) := by ring
    _ = _ := by rw [f.unit,f.unit,mul_one,mul_one]

omit [NeZero N] in
theorem block_unit (f : Flat A B F) {x0 y0 x y}
    (rank : F x y * F x0 y0 = F x y0 * F x0 y) : block F x0 y0 x y=1 := by
  unfold block
  calc
    _ = (F x y * F x0 y0) * star (F x y0) * star (F x0 y) := by ring
    _ = (F x y0 * star (F x y0)) * (F x0 y * star (F x0 y)) := by rw [rank];ring
    _ = _ := by rw [f.unit,f.unit,mul_one]

end OrderFour.Changes
