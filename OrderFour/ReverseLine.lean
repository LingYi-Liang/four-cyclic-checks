import OrderFour.AdvanceRight
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {j : Fin a} {π : ZMod N →+* ZMod (p^a)} {i : Fin p} [NeZero p]


variable (d : Band A B D R W M q b e π j) (eq : N=4*M) (sz : M=p^a*q^b) (odd : Odd M)
    (cop : Nat.Coprime p q) (sp : Spectral A B)

include d in
theorem Band.transit (op : Odd p) (full : W ⊆ T) (i k : Fin p) :
    Changes.Transit D (part π T j k) R (part π W j k)
      (part π D j.rev i) T (part π R j.rev i) W := by
  refine ⟨filter_subset _ _,filter_subset _ _,d.rows i,?_,p,op,d.width k⟩
  ext y
  simp only [part,mem_inter,mem_filter]
  exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨full t.1,t.2⟩,t.1⟩⟩

omit [NeZero p] [NeZero N] in
theorem skipped {D' T' : Finset (ZMod N)} (a : D' ⊆ D) (b : T ⊆ T')
    (r : R ⊆ D') (w : W ⊆ T) : Changes.Transit D T R W D' T' R W :=
  ⟨a,b,inter_eq_right.mpr r,inter_eq_right.mpr w,1,odd_one,(one_mul _).symm⟩

def Band.reverse (d : Band A B D R W M q b e π j)
    (eq : N=4*M) (sz : M=p^a*q^b) (odd : Odd M)
    (cop : Nat.Coprime p q) (sp : Spectral A B) (sw : W ⊆ T) :
    Band B A T W R M q b e π j.rev where
  sub := sw
  x0 := d.y0
  y0 := d.x0
  left := by rw [Fin.rev_rev];exact d.right
  right := d.left
  other := by
    intro y hy w hw x hx z hz
    rw [mul_comm (y-w)]
    exact d.other _ hx _ hz _ hy _ hw
  old := by
    intro i
    have h := (d.next eq sz odd cop sp i).reverse (Pairing.signed sp eq e)
    have symm : (fun y x : ZMod N => twisted (shearPhase e) x y) = twisted (shearPhase e) := by
      funext y x
      unfold twisted shearPhase
      rw [mul_comm x,mul_comm (lowBit x)]
    rwa [symm] at h
  signs := by
    have symm : (fun y x : ZMod N => vertical M e x y)=vertical M e := by
      funext y x
      unfold vertical shearPhase
      rw [mul_comm x,mul_comm (lowBit x)]
    rw [← symm];exact d.signs.reverse

omit [NeZero N] in
theorem unique_child (T : Finset (ZMod N)) (π : ZMod N →+* ZMod (p^a)) (j : Fin a)
    (x : ZMod N) (hx : x ∈ T) : ∃! i, x ∈ part π T j i :=
  ⟨_,mem_filter.mpr ⟨hx,rfl⟩,fun _ h => (mem_filter.mp h).2.symm⟩

end OrderFour.Advance
