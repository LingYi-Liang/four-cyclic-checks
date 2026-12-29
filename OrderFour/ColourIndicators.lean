import OrderFour.Matching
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


def SeenAt (t : Interior M A B D e P Q f π ρ j k) (i : ι) (c : ZMod 4) (u : Fin p) (s : Fin q) :=
  ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧ c ∈ palette t.eq (Q m)

def indicatorAt (t : Interior M A B D e P Q f π ρ j k) (i : ι) (c : ZMod 4) (u : Fin p) (s : Fin q) :=
  if SeenAt t i c u s then (1:ℤ) else 0

omit [Fintype ι] [NeZero p] [NeZero q] [NeZero N] in
theorem extend_rule {I J : Type} (r : I → Bool) (b : J → Bool)
    (vr : Varies r) (vb : Varies b) (A : I → J → ℤ)
    (crossed : ∀ u v s w, r u≠r v → b s≠b w →
      A u s + A v w=A u w + A v s) : Additive A := by
  have left (u v s w) (ne : r u≠r v) : A u s + A v w=A u w + A v s := by
    by_cases eq : b s=b w
    · obtain ⟨l,ll⟩ := onto_bool vb (!(b w))
      have d : b w≠b l := by rw [ll];simp
      have := crossed u v s l ne (by rw [eq];exact d)
      have := crossed u v w l ne d
      omega
    exact crossed _ _ _ _ ne eq
  intro u v s w
  by_cases e : r u=r v
  · obtain ⟨l,ll⟩ := onto_bool vr (!(r v))
    have d : r v≠r l := by rw [ll];simp
    have := left u l s w (by rw [e];exact d)
    have := left v l s w d
    omega
  exact left _ _ _ _ e

omit [Fintype ι] in
theorem StateAt.colour_only (g : ManyColours t i) (hit : StateAt t i m u s)
    (c : ZMod 4) : SeenAt t i c u s ↔ c=colour t.eq (f m) := by
  constructor
  · rintro ⟨r,gr,eq,h⟩
    obtain ⟨x,hx⟩ := (t.partition.sat r).nr
    have rx : x ∈ P m := by rw [hit.2.1];exact gr.2.2 hx
    have rm := t.separate g.reduced gr hit.1 (eq.trans hit.2.2.symm) hx rx
    subst r
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact g.same_column hit.2.1 w hw
  rintro rfl
  exact ⟨m,hit.1,hit.2.2,mem_image_of_mem _ (t.repr _)⟩

include a0 in
omit [Fintype ι] in
theorem OpenCorner.palette (c : ZMod 4) :
    SeenAt t i c u s ↔ c ∈ Advance.palette t.eq (Q m) := by
  constructor
  · rintro ⟨r,gr,eq,h⟩
    have nr : P r≠D := fun e => a0.near_empty ⟨r,gr,e,eq⟩
    have e := Interior.same_columns gr a0.group nr a0.sm (eq.trans a0.key.symm)
    rwa [e] at h
  exact fun h => ⟨m,a0.group,a0.key,h⟩

include W₀ in
omit [Fintype ι] in
theorem Window.at_most :
    (palette t.eq (Q m)).card≤2 := by
  obtain ⟨a,ha⟩ := (W₀.gate.cols false).nt
  obtain ⟨b,hb⟩ := (W₀.gate.cols true).nt
  apply small_palette _ (colour t.eq a) (colour t.eq b)
  intro y hy
  have my : y ∈ half (Q m) W₀.b (W₀.b y) := mem_filter.mpr ⟨hy,rfl⟩
  cases c : W₀.b y
  · rw [c] at my
    exact Or.inl (many t.eq (W₀.gate.cols false).rank g.many my ha)
  · rw [c] at my
    exact Or.inr (many t.eq (W₀.gate.cols true).rank g.many my hb)

include W₀ pr blocks in
theorem Window.indicators (c : ZMod 4) :
    indicatorAt t i c u s + indicatorAt t i c v w' =
      indicatorAt t i c v s + indicatorAt t i c u w' := by
  obtain ⟨l0,r0,diff⟩ := W₀.matches blocks pr
  have two : ({colour t.eq (f l),colour t.eq (f n)} : Finset (ZMod 4))=
      palette t.eq (Q m) := by
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨l0,singleton_subset_iff.mpr r0⟩
    rw [card_pair diff];exact W₀.at_most
  have empty : ¬SeenAt t i c v w' := fun ⟨_,g,k,_⟩ => a0.blank_across pr ⟨_,g,k⟩
  unfold indicatorAt
  simp only [if_neg empty,a0.palette,← two,mem_insert,mem_singleton,
    W₀.left.colour_only g,W₀.right.colour_only g]
  split_ifs <;> grind

end OrderFour.Advance
