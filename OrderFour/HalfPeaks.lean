import OrderFour.WindowRelation
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}


variable (t : Interior M A B D e P Q f π ρ j k)






variable {t}

variable [Fintype ι] {u : Fin p} {s : Fin q} (c : Corners t i u s)



open Changes

variable (g : ManyColours t i)


variable {g} (blocks : DoublePattern g) (opposite : Opposite g) {l n : ι}


variable {v : Fin p} {w' : Fin q} (a0 : OpenCorner g m u v s w')



variable {a0} (W₀ : Window a0 l n) (pr : Primes p q)
include W₀

variable {p' q' : ℕ} {d : ZMod N → Fin p'} {s₀ : ZMod N → Fin q'}

omit [Fintype ι] in
theorem Window.odd (a : Bool) : (half D W₀.r a).card%2=1 :=
  Nat.odd_iff.mp (Nat.odd_mul.mp (W₀.gate.odd t.two a false)).1

omit [Fintype ι] in
theorem Window.moves : ∃ a, ∃ x ∈ half D W₀.r a, ∃ z ∈ half D W₀.r a,
    colour t.eq x≠colour t.eq z := by
  by_contra! no
  obtain ⟨x,hx⟩ := (W₀.gate.rows false).nr
  obtain ⟨z,hz⟩ := (W₀.gate.rows true).nr
  apply g.many.not_ge
  apply small_palette _ (colour t.eq x) (colour t.eq z)
  intro y hy
  have h : y ∈ half D W₀.r (W₀.r y) := mem_filter.mpr ⟨hy,rfl⟩
  cases eq : W₀.r y
  · rw [eq] at h;exact Or.inl (no _ y h x hx)
  · rw [eq] at h;exact Or.inr (no _ y h z hz)

omit [Fintype ι] in
theorem Window.fully {a : Bool} (meas : Measured M e (half D W₀.r a) (Q m) y d) (i : Fin p') :
    ∃ x ∈ half D W₀.r a, d x=i :=
  all_letters (W₀.odd a) (fun _ => score_values _ _ _ _ _) (meas _ (t.repr m)) i

omit [Fintype ι] in
theorem Window.crossing (pr : Primes p q) :
    ∃ x z, Joint t x z ∧ W₀.r x≠W₀.r z ∧ colour t.eq x≠colour t.eq z := by
  have first := a0.test_p W₀.left (filter_subset _ _) (W₀.gate.rows true)
  have second := a0.test_q W₀.right (filter_subset _ _) (W₀.gate.rows false)
  obtain ⟨x,hx,z,hz,l,r⟩ := across_full pr.odd (pr.odd.trans pr.lt)
    (W₀.fully second) (W₀.fully first)
  obtain ⟨mx,cx⟩ := mem_filter.mp hx
  obtain ⟨mz,cz⟩ := mem_filter.mp hz
  have ne : W₀.r x≠W₀.r z := by rw [cx,cz];decide
  exact ⟨x,z,⟨mx,mz,l,r⟩,ne,fun e => ne (W₀.gate.same_colour t.sp t.eq t.odd mx mz e)⟩

omit [Fintype ι] in
theorem Window.peak (a : Bool) (hp : 2<p') (hq : 2<q')
    (out : colour t.eq y ∉ palette t.eq (Q m))
    (first : Measured M e (half D W₀.r a) (Q m) y d)
    (second : Measured M e (half D W₀.r a) (Q m) w s₀)
    (same : ∀ x ∈ half D W₀.r a, ∀ z ∈ half D W₀.r a, d x≠d z → s₀ x≠s₀ z →
      colour t.eq x=colour t.eq z) :
    OnePeak (half D W₀.r a) d ∧
      ((∃ x ∈ half D W₀.r a, ∃ z ∈ half D W₀.r a, colour t.eq x≠colour t.eq z) →
        ¬Balanced (half D W₀.r a) d ∧ ¬Balanced (half D W₀.r a) s₀) := by
  have member := t.repr m
  have part := sign_peak hp hq (W₀.odd a)
    (fun u => score_values M e u y (f m)) (fun u => score_values M e u w (f m))
    (fun _ hx _ hz eq => flat_score t.eq e _ _ (W₀.separates hx hz member out eq))
    (first _ member) (second _ member) (fun _ hx _ hz l r => flat_score t.eq e _ _ (same _ hx _ hz l r))
  refine ⟨part.1,?_⟩
  rintro ⟨x,hx,z,hz,ne⟩
  exact part.2 ⟨x,hx,z,hz,fun v => ne (W₀.separates hx hz member out v)⟩

omit [Fintype ι] in
theorem Window.wrong (hp : 2<p') (hq : 2<q')
    (out : colour t.eq y ∉ palette t.eq (Q m))
    (first : ∀ a, Measured M e (half D W₀.r a) (Q m) y d)
    (second : ∀ a, Measured M e (half D W₀.r a) (Q m) w s₀)
    (same : ∀ a, ∀ x ∈ half D W₀.r a, ∀ z ∈ half D W₀.r a, d x≠d z → s₀ x≠s₀ z →
      colour t.eq x=colour t.eq z) :
    ¬Balanced D d ∧ colour t.eq w ∉ palette t.eq (Q m) := by
  have peak (a) := W₀.peak a hp hq out (first a) (second a) (same a)
  obtain ⟨a,changed⟩ := W₀.moves
  have both := (peak a).2 changed
  constructor
  · intro all
    have e : a≠(!a) := by simp
    exact both.1 (peak_union hp (halves_union e) (halves_disjoint e)
      (peak a).1 (peak (!a)).1 all)
  · intro hit
    exact both.2 ((second a).equal t.eq hit)

end OrderFour.Advance
