import OrderFour.Synchronized
import OrderFour.Physical
import OrderFour.Population

/- Link the filtered two-by-two calculation to the marked paths.
An odd separation suffices directly. If it is absent, the certificate
has to exhibit runs retaining both entries and the low-bit test on
the specified side of the gate. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Filtering
open Rect OrderFour.Pure Tiling Finset
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}

theorem binary_test (x z u v : ZMod 4) (t : Bool)
    (half : (x-z)*(u-v)=2)
    (lo : t=false → x.val%2 ≠ z.val%2)
    (hi : t=true → u.val%2 ≠ v.val%2) :
    Digits.Hit (p:=2) (binary t) x z := by
  have d : x ≠ z := by
    intro e
    rw [e,sub_self,zero_mul] at half
    exact absurd half (by decide)
  have bound (i : ZMod 4) : i.val < 4 := ZMod.val_lt _
  cases t with
  | false =>
    refine ⟨⟨0,by simp [binary]⟩,?_,?_⟩
    · exact Nat.modEq_one
    · simpa [Digits.letter] using lo rfl
  | true =>
    have l : x.val%2=z.val%2 := by
      have aux : ∀ x z u v : ZMod 4, (x-z)*(u-v)=2 → u.val%2 ≠ v.val%2 →
          x.val%2=z.val%2 := by decide
      exact aux x z u v half (hi rfl)
    refine ⟨⟨1,by simp [binary]⟩,l,?_⟩
    change x.val/2%2 ≠ z.val/2%2
    intro e
    have := bound x
    have := bound z
    apply d
    have hv : x.val=z.val := by omega
    rw [← ZMod.natCast_zmod_val x,hv,ZMod.natCast_zmod_val]

theorem binary_colour (h : Primes p q) (x : Cyclic p q a b) :
    (h.coords a b x).1.1 = colour (show 4*p^a*q^b=4*(p^a*q^b) by ring) x := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast,map_natCast]
  rfl

def Gate (A B : Finset (Cyclic p q a b)) (x z y : Cyclic p q a b) (t : Bool) : Prop :=
  ∃ (k : ℕ) (live : Cyclic p q a b → Finset (Cyclic p q a b)),
    A.card=2*k ∧ (∀ i ∈ A, live i ⊆ B) ∧
    (∀ e, Run A B (twisted (shearPhase e)) (start A B) (finish A live k)) ∧
    y ∈ live x ∧ y ∈ live z ∧
    (t=false → lowBit x ≠ lowBit z) ∧
    (t=true → ∀ v ∈ live x, y ≠ v → lowBit y ≠ lowBit v)

theorem Gate.test (h : Primes p q) {x z y : Cyclic p q a b} {t : Bool}
    (sp : Spectral A B) (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z)
    (g : Gate A B x z y t) :
    Digits.Hit (p:=2) (binary t) (h.coords a b x).1.1 (h.coords a b z).1.1 := by
  obtain ⟨k,live,size,sub,runs,xy,zy,lo,hi⟩ := g
  have eq : 4*p^a*q^b = 4*(p^a*q^b) := by ring
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
  have pos : 0 < k := by have := card_pos.mpr sp.1;omega
  obtain ⟨v,ne',ev,_,prod,_⟩ := retained eq odd sp pos size sub runs hx hz ne xy zy
  rw [binary_colour,binary_colour]
  apply binary_test _ _ _ _ t prod
  · simpa only [colour_low] using lo
  · simp only [colour_low]
    exact fun ht => hi ht v (by rw [ev];simp) ne'

def Passes (h : Primes p q) (A B : Finset (Cyclic p q a b))
    (x z y : Cyclic p q a b) (t : Bool) (L : Finset (Fin a)) (R : Finset (Fin b)) :=
  Digits.Hit L (h.coords a b x).1.2 (h.coords a b z).1.2 ∨
  Digits.Hit R (h.coords a b x).2 (h.coords a b z).2 ∨ Gate A B x z y t

theorem Passes.separates {x z y : Cyclic p q a b} {t : Bool}
    {L : Finset (Fin a)} {R : Finset (Fin b)}
    (s : Passes h A B x z y t L R) (sp : Spectral A B) (hx : x ∈ A) (hz : z ∈ A)
    (ne : x ≠ z) : Tiling.separates (h.coords a b) (binary t) L R x z := by
  rcases s with u|v|g
  · exact Or.inr (Or.inl u)
  · exact Or.inr (Or.inr v)
  · exact Or.inl (g.test h sp hx hz ne)

end OrderFour.Filtering
