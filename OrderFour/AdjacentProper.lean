import OrderFour.ProperOverlap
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

/-- A proper support of two colours with no separated pair across
the colours. The differing pair x,z has the first colour. -/
structure Unseparated (t : Interior M A B D e P Q f π ρ j k) (i : ι) (x z y : ZMod N) : Prop where
  group : sameGroup t.dep j k D i
  proper : P i≠D
  hx : x ∈ P i
  hz : z ∈ P i
  hy : y ∈ P i
  like : colour t.eq x=colour t.eq z
  diff : colour t.eq x≠colour t.eq y
  left : digitsOf π x j.rev.val≠digitsOf π z j.rev.val
  right : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val
  fixed : ∀ a ∈ P i, ∀ b ∈ P i, colour t.eq a ≠ colour t.eq b →
    digitsOf π a j.rev.val=digitsOf π b j.rev.val ∨ digitsOf ρ a k.rev.val=digitsOf ρ b k.rev.val

variable (v : Unseparated t i x z y)
include v

theorem Unseparated.covers : ∀ u ∈ P i,
    colour t.eq u=colour t.eq x ∨ colour t.eq u=colour t.eq y :=
  cover_two v.hx v.hy v.diff (t.proper v.group v.proper).2

theorem Unseparated.constancy {d l : ℕ} (hp : 2<d) (a : ZMod N → Fin d) (b : ZMod N → Fin l)
    (no : ∀ u ∈ P i, ∀ v ∈ P i, colour t.eq u ≠ colour t.eq v →
      a u=a v ∨ b u=b v) (varies : b x≠b z)
    (one : Balanced (patch t.eq (P i) (colour t.eq x)) a)
    (two : Balanced (patch t.eq (P i) (colour t.eq y)) a) : False := by
  have mx : x ∈ patch t.eq (P i) (colour t.eq x) := mem_filter.mpr ⟨v.hx,rfl⟩
  have mz : z ∈ patch t.eq (P i) (colour t.eq x) := mem_filter.mpr ⟨v.hz,v.like.symm⟩
  have my : y ∈ patch t.eq (P i) (colour t.eq y) := mem_filter.mpr ⟨v.hy,rfl⟩
  obtain ⟨_,h⟩ := forced_fixed (h:=b) one two ⟨x,mx⟩ ⟨y,my⟩ hp (by
    intro a ha b hb d
    obtain ⟨ma,eq⟩ := mem_filter.mp ha
    obtain ⟨mb,le⟩ := mem_filter.mp hb
    exact (no _ ma _ mb (by rw [eq,le];exact v.diff)).resolve_left d)
  exact varies ((h _ (mem_union_left _ mx)).trans (h _ (mem_union_left _ mz)).symm)

theorem Unseparated.nearby (hp : 2<p) (hq : 2<q)
    (gm : sameGroup t.dep j k D m) (sm : P m≠D) (mx : x ∈ P m)
    {u : Fin p} {s : Fin q} (edge : u=0 ∨ s=0)
    (red : t.Reduced) (eq : t.key m=location t i u s) : P m=P i := by
  have home : t.key i=location t i 0 0 := by simp [location]
  by_contra ne
  by_cases g : u=0
  · subst u
    by_cases neq : s=0
    · subst s
      exact ne (congrArg P (t.separate red gm v.group (eq.trans home.symm) mx v.hx))
    have axis := t.near_q v.group.2.2 (y:=f m) (w:=f i) eq home neq
    obtain ⟨a,b⟩ := proper_uniform v.group gm v.proper sm (Ne.symm ne) v.hx v.hy v.diff mx axis
    exact v.constancy hq _ (fun z => digitsOf π z j.rev.val)
      (fun _ ha _ hb d => (v.fixed _ ha _ hb d).symm) v.left a b
  have s0 := edge.resolve_left g
  subst s
  have axis := t.near_p v.group.2.2 (y:=f m) (w:=f i) eq home g
  obtain ⟨a,b⟩ := proper_uniform v.group gm v.proper sm (Ne.symm ne) v.hx v.hy v.diff mx axis
  exact v.constancy hp _ (fun z => digitsOf ρ z k.rev.val) v.fixed v.right a b

end OrderFour.Advance
