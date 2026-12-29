import OrderFour.Transport
set_option autoImplicit false
noncomputable section
namespace OrderFour.Reduction
open Matrix Finset
variable {N M k : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- The unreduced conclusions needed from the binary planes of
Section 5. The other identities needed by the mask argument are
derived from the actual Fourier pair. -/
structure Planes (σ : ↥A ≃ ↥B) (odd : Odd k) (e : Bool) (type : ↥A → ↥B → Bool) where
  L : Op A
  dl : lo A * L = L * lo A
  el : hi A e * L = L * hi A e
  ln : L * transport σ odd e Filtering.bit = transport σ odd e Filtering.bit * L
  low : let C := 1-transport σ odd e Selections.highBit
        lo A * C * L = C * (1-lo A) * L
  high : let G := 1-transport σ odd e Filtering.bit
         G * hi A e * (1-L) = (1-hi A e) * G * (1-L)
  read : ∀ i j, ((1-L)*raw σ e) i j = if type i (σ j) then raw σ e i j else 0

variable {σ : ↥A ≃ ↥B} {odd : Odd k} {e : Bool} {f g : ↥A → ↥B → Bool}

theorem Planes.reduced (p : Planes σ odd e f) (sp : Spectral A B)
    (eq : N=4*M) (even : 2 ∣ A.card) :
    Bridge.Reduced (red A (transport σ odd e Filtering.bit))
      (1-red A (transport σ odd e Selections.highBit))
      (red A (lo A)) (red A (hi A e)) (red A p.L) (red A (raw σ e)) := by
  constructor
  · exact red_add
  · rw [← map_mul,← map_mul,commute_low σ sp eq odd e]
  · rw [← map_mul,← map_mul,p.dl]
  · rw [← map_mul,← map_mul,p.ln]
  · rw [← map_mul,← map_mul,p.el]
  · have hz := zero_gram σ sp eq even odd e Selections.highBit
    rw [sub_mul,one_mul]
    have part : red A (transport σ odd e Selections.highBit) *
        red A (transport σ odd e Filtering.bit) = 0 := by
      rw [show transport σ odd e Filtering.bit = raw σ e * scale σ odd Filtering.bit * backward σ e from rfl,
        map_mul,map_mul,← mul_assoc,← mul_assoc,hz,
        zero_mul,zero_mul]
    rw [part,sub_zero]
  · exact zero_gram σ sp eq even odd e Filtering.bit
  · have l := congrArg (red A) p.low
    simpa only [map_mul,map_sub,map_one] using l
  · have r := congrArg (red A) p.high
    simpa only [map_mul,map_sub,map_one] using r

theorem Planes.mask (p : Planes σ odd e f) (i j : ↥A) :
    ((1-red A p.L)*red A (raw σ e)) i j =
      if f i (σ j) then red A (raw σ e) i j else 0 := by
  have h := congrArg reduce (p.read i j)
  rw [← map_one (red A),← map_sub,← map_mul]
  change reduce (((1-p.L)*raw σ e) i j) =
    if f i (σ j) then reduce (raw σ e i j) else 0
  rw [h]
  split <;> simp

theorem same_direction (sp : Spectral A B) (eq : N=4*M) (even : 2 ∣ A.card)
    (p : Planes σ odd false f) (t : Planes σ odd true g) : f=g := by
  have left := p.reduced sp eq even
  have right := t.reduced sp eq even
  rw [reduce_transport,reduce_transport,red_shear,red_raw] at right
  funext i w
  obtain ⟨j,rfl⟩ := σ.surjective w
  have m := t.mask i j
  rw [red_raw] at m
  exact Bridge.sameMask left right (fun X => X i j)
    (entry_ne false i.val (σ j).val) _ _ (p.mask i j) m

end OrderFour.Reduction
