import OrderFour.TwoSigns
import OrderFour.Recovery

/- A two-way change stated only in terms of physical rectangles,
the four saturation conditions and the odd-prefix annihilator. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool}

def half (D : Finset (ZMod N)) (r : ZMod N → Bool) (i : Bool) := D.filter (fun x => r x=i)

structure Switch (M : ℕ) (A B : Finset (ZMod N)) (e : Bool)
    (D W : Finset (ZMod N)) (r t : ZMod N → Bool) : Prop where
  sub : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ W, ∀ w ∈ W, (M:ZMod N) ∣ (x-z)*(y-w)
  rows : ∀ i, Saturated A B (twisted (shearPhase e)) (half D r i) W
  cols : ∀ j, Saturated A B (twisted (shearPhase e)) D (half W t j)

theorem Switch.reverse (gate : Switch M A B e D W r t) (sp : Spectral A B)
    (eq : N=4*M) : Switch M B A e W D t r := by
  have sw : (fun y x : ZMod N => twisted (shearPhase e) x y) = twisted (shearPhase e) := by
    funext y x
    unfold twisted shearPhase
    rw [mul_comm x,mul_comm (lowBit x)]
  have ff := Pairing.signed sp eq e
  refine ⟨fun y hy w hw x hx z hz => ?_,fun j => ?_,fun i => ?_⟩
  · rw [mul_comm];exact gate.sub _ hx _ hz _ hy _ hw
  · rw [← sw];exact (gate.cols j).reverse ff
  · rw [← sw];exact (gate.rows i).reverse ff

theorem Switch.equal_card (gate : Switch M A B e D W r t) (j : Bool) :
    D.card=2*(half D r j).card := by
  have h := Nat.mul_right_cancel (card_pos.mpr (gate.rows true).nt)
    ((gate.rows true).size.trans (gate.rows false).size.symm)
  have k : (half D r false).card+(half D r true).card=D.card := Selections.split_card D r
  cases j <;> omega

theorem Switch.odd (gate : Switch M A B e D W r t) (m : B.card%4=2) (i j : Bool) :
    Odd ((half D r i).card * (half W t j).card) := by
  have e := (gate.cols j).size
  rw [gate.equal_card i,mul_assoc] at e
  rw [Nat.odd_iff]
  omega

theorem Switch.same_colour (gate : Switch M A B e D W r t)
    (sp : Spectral A B) (eq : N=4*M) (odd : Odd M)
    {x z} (hx : x ∈ D) (hz : z ∈ D) (he : colour eq x = colour eq z) : r x=r z := by
  by_contra ne
  have f := Pairing.signed sp eq e
  have sat := gate.rows (r x)
  have xr : x ∈ half D r (r x) := mem_filter.mpr ⟨hx,rfl⟩
  have zr : z ∉ half D r (r x) := fun h => ne (mem_filter.mp h).2.symm
  have zero := (sat.reverse f).outside f.col xr ((gate.cols false).rows hz) zr
  have sub : ({x,z} : Finset (ZMod N)) ⊆ D := by
    intro i hi
    rcases mem_insert.mp hi with rfl|t
    · exact hx
    · rw [mem_singleton.mp t];exact hz
  have ht : ∀ y ∈ ({x,z} : Finset (ZMod N)), colour eq y = colour eq z := by
    intro y hy
    rcases mem_insert.mp hy with rfl|v
    · exact he
    · rw [mem_singleton.mp v]
  have rk := constant_colour (D:=W) (T:={x,z}) eq odd e
    (fun i hi j hj => (ht _ hi).trans (ht _ hj).symm)
    (by intro y hy w hw i hi j hj; rw [mul_comm];exact gate.sub _ (sub hi) _ (sub hj) _ hy _ hw)
  have swap : (fun y x : ZMod N => twisted (shearPhase e) x y) = twisted (shearPhase e) := by
    funext y x
    unfold twisted shearPhase
    rw [mul_comm x,mul_comm (lowBit x)]
  rw [← swap] at rk
  obtain ⟨y,hy⟩ := sat.nt
  have id : corr (fun y x => twisted (shearPhase e) x y) W z x =
      ∑ _w ∈ W, twisted (shearPhase e) z y * star (twisted (shearPhase e) x y) := by
    exact sum_congr rfl fun w hw => proportional f.col rk hw hy (by simp) (by simp)
  rw [id,sum_const,nsmul_eq_mul] at zero
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr sat.nt).ne')
    (mul_ne_zero (f.row.ne _ _) (star_ne_zero.mpr (f.row.ne _ _))) zero

end OrderFour.Changes
