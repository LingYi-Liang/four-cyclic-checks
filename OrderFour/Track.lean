import OrderFour.Past
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool} {J : ZMod N → ZMod N → Prop}

variable {p q a b u v : ℕ}
variable {α : ZMod N → Atoms.Stream p} {β : ZMod N → Atoms.Stream q}
variable {L L' : ZMod N → Finset (Fin a)} {S S' : ZMod N → Finset (Fin b)}

variable {H H' : ZMod N → ZMod N → Finset (Fin a)}
variable {G G' : ZMod N → ZMod N → Finset (Fin b)}

/-- No choice of representatives. Record the actual history at
every entry, then prove that it is independent of the row. -/
structure Track (F : ZMod N → ZMod N → ℂ) (D R W : Finset (ZMod N))
    (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    (H : ZMod N → ZMod N → Finset (Fin a))
    (G : ZMod N → ZMod N → Finset (Fin b)) (u v : ℕ) : Prop where
  each : ∀ x ∈ R, Past F D R W α β (H x) (G x) u v
  same : ∀ x ∈ R, ∀ z ∈ R, ∀ y ∈ W, H x y=H z y ∧ G x y=G z y

omit [NeZero N] in
theorem Track.start (F : ZMod N → ZMod N → ℂ) (D : Finset (ZMod N))
    (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q) (y : ZMod N) :
    Track F D D {y} α β (fun _ _ => (∅ : Finset (Fin a)))
      (fun _ _ => (∅ : Finset (Fin b))) 0 0 :=
  ⟨fun _ _ => ⟨fun _ _ => rfl,fun _ _ => rfl,initial _ _ _ _⟩,fun _ _ _ _ _ _ => ⟨rfl,rfl⟩⟩

omit [NeZero N] in
theorem Track.skip {D' : Finset (ZMod N)} (old : Track F D R T α β H G u v)
    (sub : D' ⊆ D) : Track F D' (D' ∩ R) T α β H G u v :=
  ⟨fun x hx => by
      have z := old.each x (mem_inter.mp hx).2
      exact ⟨z.boundL,z.boundR,z.sep.restrict sub⟩,
    fun _ hx _ hz => old.same _ (mem_inter.mp hx).2 _ (mem_inter.mp hz).2⟩

theorem Track.split (gate : Switch M A B e D W r t) (sp : Spectral A B) (eq : N=4*M)
    (two : B.card%4=2) (i : Bool)
    (old : ∀ j, Track (twisted (shearPhase e)) D D (half W t j) α β H G u v) :
    Track (twisted (shearPhase e)) D (half D r i) W α β H G u v := by
  constructor
  · intro x hx
    exact split_invariant gate sp eq two (fun j => (old j).each _ (mem_filter.mp hx).1) i
  · exact fun x hx z hz y hy => (old (t y)).same _ (mem_filter.mp hx).1 _
      (mem_filter.mp hz).1 y (mem_filter.mpr ⟨hy,rfl⟩)

theorem Track.before_restore [NeZero p] [NeZero q] (h : Primes p q)
    (gate : Switch M A B e D W r t) (sp : Spectral A B) (eq : N=4*M)
    (width : W.card=2*p^u*q^v)
    (old : ∀ i, Track (twisted (shearPhase e)) D (half D r i) W α β H G u v)
    {x z y} (hx : x ∈ D) (hz : z ∈ D) (hy : y ∈ W) :
    H x y=H z y ∧ G x y=G z y := by
  have mx : x ∈ half D r (r x) := mem_filter.mpr ⟨hx,rfl⟩
  have mz : z ∈ half D r (r z) := mem_filter.mpr ⟨hz,rfl⟩
  by_cases same : r x=r z
  · rw [same] at mx
    exact (old _).same _ mx _ mz _ hy
  have a := (old _).each _ mx
  have b := (old _).each _ mz
  cases xx : r x <;> cases zz : r z
  · exact (same (xx.trans zz.symm)).elim
  · rw [xx] at a
    rw [zz] at b
    exact restoration_history h gate sp eq width a b y hy
  · rw [xx] at a
    rw [zz] at b
    have pair := restoration_history h gate sp eq width b a y hy
    exact ⟨pair.1.symm,pair.2.symm⟩
  · exact (same (xx.trans zz.symm)).elim

theorem Track.restore [NeZero p] [NeZero q] (h : Primes p q)
    (gate : Switch M A B e D W r t) (sp : Spectral A B) (eq : N=4*M)
    (width : W.card=2*p^u*q^v)
    (old : ∀ i, Track (twisted (shearPhase e)) D (half D r i) W α β H G u v)
    (j : Bool) : Track (twisted (shearPhase e)) D D (half W t j) α β H G u v := by
  constructor
  · intro x hx
    have m : x ∈ half D r (r x) := mem_filter.mpr ⟨hx,rfl⟩
    have past := (old _).each _ m
    have sub : half W t j ⊆ W := filter_subset _ _
    refine ⟨fun _ hy => past.boundL _ (sub hy),fun _ hy => past.boundR _ (sub hy),?_⟩
    intro y hy z hz ne bad
    exact (bad (at_restoration gate (r x) j past.sep y hy z hz ne)).elim
  · exact fun _ hx _ hz _ hy => Track.before_restore h gate sp eq width old
      hx hz (mem_filter.mp hy).1

end OrderFour.History
