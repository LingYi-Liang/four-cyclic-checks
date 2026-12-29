import OrderFour.Nested
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool}

variable {D' W' : Finset (ZMod N)} {r' t' : ZMod N → Bool}

def MeetsBoth (D' : Finset (ZMod N)) (r : ZMod N → Bool) :=
  ∃ x ∈ D', ∃ z ∈ D', r x ≠ r z

/-- If a low split and a high restoration were successive,
the smaller row class would have a single low bit. -/
theorem low_high (sp : Spectral A B) (eq : N=4*M) (odd : Odd M)
    (two : B.card%4=2)
    (g : Switch M A B e D W r t) (h : Switch M A B e D' W' r' t')
    (sub : D' ⊆ D) (sup : W ⊆ W') (low : ByLow D r) (high : ByLow W' t')
    (both : MeetsBoth D' r) : False := by
  have bad : ¬ByLow W t := fun k => g.unique sp eq two k low
  unfold ByLow at bad
  push Not at bad
  obtain ⟨y,hy,w,hw,sep,same⟩ := bad
  have diff : colour eq y ≠ colour eq w :=
    fun c => sep ((g.reverse sp eq).same_colour sp.symm eq odd hy hw c)
  have together := (h.split_eq high (sup hy) (sup hw)).mpr same
  obtain ⟨x,hx,z,hz,d⟩ := both
  have ne := low _ (sub hx) _ (sub hz) d
  have he : (colour eq y).val%2 = (colour eq w).val%2 := by
    rw [colour_low,colour_low];exact bits_equal same
  have hn : (colour eq x).val%2 ≠ (colour eq z).val%2 := by
    rw [colour_low,colour_low]
    exact fun l => ne (by unfold bit;rw [l])
  have aux : ∀ i j k l : ZMod 4, i.val%2≠j.val%2 → k.val%2=l.val%2 →
      (i-j)*(k-l)=0 → k=l := by decide
  have comp := (h.cols (t' w)).rank.compatible eq hx hz
    (mem_filter.mpr ⟨sup hy,together⟩) (mem_filter.mpr ⟨sup hw,rfl⟩)
  exact diff (aux _ _ _ _ hn he (comp (Or.inr he)))

/-- Two consecutive changes have nested whole rectangles. In the
forward split case the smaller rows meet both old halves. In the
reverse split case the smaller columns meet both new halves. -/
theorem same_direction (sp : Spectral A B) (eq : N=4*M) (odd : Odd M)
    (two : B.card%4=2)
    (g : Switch M A B e D W r t) (h : Switch M A B e D' W' r' t')
    (sub : D' ⊆ D) (sup : W ⊆ W')
    (both : MeetsBoth D' r ∨ MeetsBoth W t') : ByLow W t ↔ ByLow W' t' := by
  constructor
  · intro hw
    rcases h.directions sp eq odd with l|r
    · have d := nested sp eq g h hw l sub sup
      omega
    · exact r
  · intro hw
    rcases g.directions sp eq odd with l|r
    · exfalso
      rcases both with b|b
      · exact low_high sp eq odd two g h sub sup l hw b
      · have num : A.card%4=2 := by rw [sp.2.1,two]
        exact low_high sp.symm eq odd num (h.reverse sp eq) (g.reverse sp eq) sup sub hw l b
    · exact r

end OrderFour.Changes
