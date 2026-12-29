import OrderFour.FlatPrefix
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {j : Fin a} {π : ZMod N →+* ZMod (p^a)} {i : Fin p} [NeZero p]

def digitsOf (π : ZMod N →+* ZMod (p^a)) (x : ZMod N) := seq (π x)

def part (π : ZMod N →+* ZMod (p^a)) (D : Finset (ZMod N)) (j : Fin a) (i : Fin p) :=
  D.filter (fun x => digitsOf π x j.val=i)

/-- A complete physical column line before choosing permutations.
All input rectangles are saturated. Only proportionality of the
binary signs is assumed across the different letters. -/
structure Band (A B D R W : Finset (ZMod N)) (M q b : ℕ) (e : Bool)
    (π : ZMod N →+* ZMod (p^a)) (j : Fin a) where
  sub : R ⊆ D
  x0 : Word p
  y0 : Word p
  left : ∀ x ∈ R, prefixOf (digitsOf π x) j.rev.val=x0
  right : ∀ y ∈ W, prefixOf (digitsOf π y) j.val=y0
  other : ∀ x ∈ R, ∀ z ∈ R, ∀ y ∈ W, ∀ w ∈ W, (q:ZMod N)^b ∣ (x-z)*(y-w)
  old : ∀ i, Saturated A B (twisted (shearPhase e)) R (part π W j i)
  signs : RankOne (vertical M e) R W

variable (d : Band A B D R W M q b e π j)
include d

theorem Band.subset : W ⊆ B := by
  intro y hy
  apply (d.old (digitsOf π y j.val)).cols
  exact mem_filter.mpr ⟨hy,rfl⟩

theorem Band.width (i : Fin p) : W.card = p*(part π W j i).card := by
  have eq (k) : (part π W j k).card=(part π W j i).card :=
    Nat.mul_left_cancel (card_pos.mpr (d.old i).nr) ((d.old k).size.trans (d.old i).size.symm)
  have sum : W.card=∑ k, (part π W j k).card :=
    card_eq_sum_card_fiberwise (f:=fun y => digitsOf π y j.val) (fun _ _ => mem_univ _)
  rw [sum,sum_const_nat (fun k _ => eq k),card_univ,Fintype.card_fin]

theorem Band.rows (i : Fin p) : part π D j.rev i ∩ R=part π R j.rev i := by
  ext x
  simp only [part,mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨d.sub h.1,h.2⟩,h.1⟩⟩

theorem Band.ann (sz : M=p^a*q^b) (cop : Nat.Coprime p q) (i : Fin p)
    (hx : x ∈ part π R j.rev i) (hz : z ∈ part π R j.rev i) (hy : y ∈ W) (hw : w ∈ W) :
    (↑M : ZMod N) ∣ (x-z)*(y-w) := by
  obtain ⟨hx,cx⟩ := mem_filter.mp hx
  obtain ⟨hz,cz⟩ := mem_filter.mp hz
  have same : prefixOf (digitsOf π x) (j.rev.val+1)=prefixOf (digitsOf π z) (j.rev.val+1) := by
    rw [prefixOf,prefixOf,cx,cz,d.left x hx,d.left z hz]
  have X := same_from_digits π (show j.rev.val+1 ≤ a from j.rev.isLt) same
  have Y := same_from_digits π j.isLt.le ((d.right y hy).trans (d.right w hw).symm)
  rw [sz,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  have m : IsCoprime ((p:ZMod N)^a) ((q:ZMod N)^b) := by
    simpa only [Nat.cast_pow] using (cop.pow a b).cast (R:=ZMod N)
  exact m.mul_dvd (X.product Y (by rw [Fin.val_rev];omega)) (d.other _ hx _ hz _ hy _ hw)

theorem Band.next (eq : N=4*M) (sz : M=p^a*q^b) (odd : Odd M)
    (cop : Nat.Coprime p q) (sp : Spectral A B) (i : Fin p) :
    Saturated A B (twisted (shearPhase e)) (part π R j.rev i) W := by
  have flat := deformed sp eq e
  apply advance flat (fun k => part π R j.rev k) (fun _ => W)
    (fun _ => (filter_subset _ _).trans (d.old i).rows) (fun _ => d.subset) _ _ sp.symm.1 i
  · intro k
    apply (rank_iff eq odd e (fun _ hx _ hz _ hy _ hw => d.ann sz cop k hx hz hy hw)).mpr
    exact fun _ hx _ hz y hy w hw => d.signs _ (mem_filter.mp hx).1 _ (mem_filter.mp hz).1 y hy w hw
  · have sum : R.card=∑ k, (part π R j.rev k).card :=
      card_eq_sum_card_fiberwise (f:=fun y => digitsOf π y j.rev.val) (fun _ _ => mem_univ _)
    rw [← sum_mul,← sum,Fintype.card_fin,d.width i,← (d.old i).size]
    ring

end OrderFour.Advance
