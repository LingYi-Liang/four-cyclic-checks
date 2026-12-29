import OrderFour.NonemptyBlock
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

include a0
theorem OpenCorner.within (pr : Primes p q) (pair : Joint t x z)
    (same : colour t.eq x=colour t.eq z) :
    t.coeff x z (location t i u s)=2*((Q i).card:ℤ) := by
  have rel : x ∈ P m ↔ z ∈ P m := by
    rw [t.saturated_colour a0.group pair.hx,t.saturated_colour a0.group pair.hz,same]
  by_cases mx : x ∈ P m
  · rw [← a0.key,t.single g.reduced pair.hx pair.left pair.right a0.group mx,
      same_weight t mx (rel.mp mx) same,a0.twice]
    push_cast;rfl
  obtain ⟨⟨l,_,pl,ql⟩,_⟩ := a0.restorable pr
  have xl : x ∈ P l := pl ▸ (mem_sdiff.mpr ⟨pair.hx,mx⟩ : x ∈ D \ P m)
  have zl : z ∈ P l := pl ▸ (mem_sdiff.mpr ⟨pair.hz,mt rel.mpr mx⟩ : z ∈ D \ P m)
  have gl := t.rel pair.hx pair.left pair.right xl zl
  have lab : t.key l=location t i u s :=
    (t.address a0.group (show f l ∈ Q m by rw [← ql];exact t.repr _)).trans a0.key
  rw [← lab,t.single g.reduced pair.hx pair.left pair.right gl xl,same_weight t xl zl same,
    ql,a0.twice]
  push_cast;rfl

theorem OpenCorner.blank_across (pr : Primes p q) : ¬occupied t i v w' := by
  obtain ⟨x,hx,z,hz,pair,same⟩ := a0.witness
  rintro ⟨n,gn,key⟩
  have other : OpenCorner g n v u w' s :=
    ⟨gn,key,fun h => a0.far_empty ((g.present _ _).mpr h),a0.along,a0.across⟩
  have zero := a0.none_across pair same hx hz
  rw [other.within pr pair same] at zero
  have pos := card_pos.mpr (t.partition.sat i).nt
  omega

omit a0 in
theorem DoublePattern.separated (blocks : DoublePattern g) (pr : Primes p q) :
    ∃ x z, Joint t x z ∧ colour t.eq x=colour t.eq z := by
  obtain ⟨_,_,_,_,_,h⟩ := blocks.corner pr
  obtain ⟨x,_,z,_,p,q⟩ := h.witness
  exact ⟨_,_,p,q⟩

omit a0 in
theorem DoublePattern.exact (blocks : DoublePattern g) (pr : Primes p q)
    (d : g.row u≠g.col s) (a : g.row v=g.col s) (b : g.row u=g.col w') :
    occupied t i u s ↔ ¬occupied t i v w' := by
  constructor
  · rintro ⟨m,gm,key⟩
    exact (show OpenCorner g m u v s w' from ⟨gm,key,d,a,b⟩).blank_across pr
  intro no
  by_contra empty
  obtain ⟨x,z,pair,same⟩ := blocks.separated pr
  have val (a b) (e : ¬occupied t i a b) : panel t i x z a b=0 :=
    t.absent pair.hx pair.left pair.right _ (fun _ g h => (e ⟨_,g,h⟩).elim)
  have whole (a b) (e : g.row a=g.col b) : panel t i x z a b=((Q i).card:ℤ) := by
    obtain ⟨m,g0,p,k⟩ := g.point a b e
    change t.coeff x z (location t i a b)=_
    rw [g.full_value pair g0 p k,contrast,same_sign t.eq _ same,sign_square,mul_one]
  have law : Additive (panel t i x z) := t.additive pair.hx pair.hz pair.left pair.right _
  have r := law u v s w'
  rw [val _ _ empty,val _ _ no,whole _ _ b,whole _ _ a] at r
  have := card_pos.mpr (t.partition.sat i).nt
  omega

end OrderFour.Advance
