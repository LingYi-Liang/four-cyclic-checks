import OrderFour.Certification
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool} {J : ZMod N → ZMod N → Prop}

/-- J records separation by already selected digits. For any
unseparated pair the actual row set is maximal in its odd parent
for the phase ratio of that pair. Only even widths can have one. -/
def Maximal (F : ZMod N → ZMod N → ℂ) (D R T : Finset (ZMod N))
    (J : ZMod N → ZMod N → Prop) :=
  ∀ y ∈ T, ∀ w ∈ T, y ≠ w → ¬J y w →
    2 ∣ T.card ∧ ∀ x ∈ R, ∀ z ∈ D, F x y * F z w=F x w * F z y → z ∈ R

def Apart (T : Finset (ZMod N)) (J : ZMod N → ZMod N → Prop) :=
  ∀ y ∈ T, ∀ w ∈ T, y ≠ w → J y w

omit [NeZero N] in
theorem initial (F : ZMod N → ZMod N → ℂ) (D : Finset (ZMod N)) (y : ZMod N)
    (J : ZMod N → ZMod N → Prop) : Maximal F D D {y} J := by
  intro u hu w hw ne
  exact (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hw).symm)).elim

omit [NeZero N] in
theorem Maximal.full (h : Maximal F D R T J) (odd : Odd T.card) : Apart T J := by
  intro y hy w hw ne
  by_contra no
  have := (h y hy w hw ne no).1
  rw [Nat.odd_iff] at odd
  omega

omit [NeZero N] in
theorem Maximal.restrict {D' : Finset (ZMod N)}
    (h : Maximal F D R T J) (sub : D' ⊆ D) : Maximal F D' (D' ∩ R) T J := by
  intro y hy w hw ne no
  obtain ⟨b,fill⟩ := h y hy w hw ne no
  exact ⟨b,fun x hx z hz g => mem_inter.mpr
    ⟨hz,fill _ (mem_inter.mp hx).2 _ (sub hz) g⟩⟩

omit [NeZero N] in
/-- A full odd line separates any two entries arriving from
different packets. Within a packet the old selections persist. -/
theorem advance {D' T' : Finset (ZMod N)}
    {ι : Type*} {Ts : ι → Finset (ZMod N)}
    (Ji : ι → ZMod N → ZMod N → Prop)
    (old : ∀ i, Maximal F D R (Ts i) (Ji i))
    (sub : D' ⊆ D) (size : ∀ i, (Ts i).card ∣ T'.card)
    (link : ∀ y ∈ T', ∀ w ∈ T', ¬J y w →
      ∃ i, y ∈ Ts i ∧ w ∈ Ts i ∧ ¬Ji i y w) :
    Maximal F D' (D' ∩ R) T' J := by
  intro y hy w hw ne no
  obtain ⟨i,yi,wi,no'⟩ := link y hy w hw no
  obtain ⟨d,h⟩ := (old i).restrict sub y yi w wi ne no'
  exact ⟨d.trans (size i),h⟩

theorem split (gate : Switch M A B e D W r t) (sp : Spectral A B) (eq : N=4*M)
    (two : B.card%4=2)
    (prev : ∀ j, Maximal (twisted (shearPhase e)) D D (half W t j) J) (i : Bool) :
    Maximal (twisted (shearPhase e)) D (half D r i) W J := by
  intro y hy w hw ne no
  have diff : t y ≠ t w := by
    intro h
    have odd := gate.odd two i (t y)
    have dv := (prev (t y) y (mem_filter.mpr ⟨hy,rfl⟩) w
      (mem_filter.mpr ⟨hw,h.symm⟩) ne no).1
    have d : 2 ∣ (half D r i).card*(half W t (t y)).card := dvd_mul_of_dvd_right dv _
    rw [Nat.odd_iff] at odd
    omega
  refine ⟨⟨_,(gate.reverse sp eq).equal_card false⟩,?_⟩
  intro x hx z hz t'
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  refine ⟨hz,?_⟩
  by_contra nz
  exact gate.distinct sp eq hx hz hy hw (fun e => nz (e.symm.trans ex)) diff t'

omit [NeZero N] in
/-- Any subset that is proportional on the whole parent is
separated after a restoration. This is the key use of maximality. -/
theorem restore {U : Finset (ZMod N)} (h : Maximal F D R T J)
    (ne : R.Nonempty) (miss : ∃ x ∈ D, x ∉ R) (sub : U ⊆ T) (rank : RankOne F D U)
    (rd : R ⊆ D) : Apart U J := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨z,hz,no⟩ := miss
  intro y hy w hw diff
  by_contra bad
  have hm := (h y (sub hy) w (sub hw) diff bad).2
  exact no (hm x hx z hz (rank x (rd hx) z hz y hy w hw))

theorem at_restoration (gate : Switch M A B e D W r t) (i j : Bool)
    (prev : Maximal (twisted (shearPhase e)) D (half D r i) W J) :
    Apart (half W t j) J := by
  obtain ⟨z,hz⟩ := (gate.rows (!i)).nr
  obtain ⟨hz,v⟩ := mem_filter.mp hz
  have miss : z ∉ half D r i := fun h => by
    have eq := v.symm.trans (mem_filter.mp h).2
    simp at eq
  exact restore prev (gate.rows i).nr ⟨z,hz,miss⟩ (filter_subset _ _)
    (gate.cols j).rank (filter_subset _ _)

end OrderFour.History
