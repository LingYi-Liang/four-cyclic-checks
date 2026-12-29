import OrderFour.LocalReduction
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
variable [Fintype ι] {u : Fin p} {s : Fin q}
open Changes
variable (g : ManyColours t i)

variable (h : HiddenRun t i)
include h
omit [Fintype ι]

theorem HiddenRun.corner :
    ∃ y ∈ D, colour t.eq y≠colour t.eq h.data.x ∧
      (∀ w ∈ D, colour t.eq w≠colour t.eq h.data.x →
        primary π j w=primary π j y ∧ primary ρ k w=primary ρ k y) ∧
      (∀ w ∈ D, primary π j w=primary π j y ∨ primary ρ k w=primary ρ k y) := by
  let g := h.data
  let a := primary π j
  let b := primary ρ k
  let c := colour t.eq
  have avoid (v) (hv : v ∈ D) (w) (hw : w ∈ D) (ne : c v≠c w) :
      a v=a w ∨ b v=b w :=
    or_iff_not_imp_left.mpr fun n => Classical.byContradiction fun m => ne (h.hidden _ _ ⟨hv,hw,n,m⟩)
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ D, c y≠c g.x := by
    by_contra! no
    exact g.many.not_ge (small_palette t.eq (c g.x) (c g.x) fun _ hu => Or.inl (no _ hu))
  obtain ⟨z,hz,n1,n2⟩ : ∃ z ∈ D, c z≠c g.x ∧ c z≠c y := by
    by_contra! no
    exact g.many.not_ge (small_palette t.eq (c g.x) (c y) fun u hu =>
      or_iff_not_imp_left.mpr (no u hu))
  have one : c g.x=c g.z := h.hidden _ _ ⟨g.hx,g.hz,g.left,g.right⟩
  have ax : a g.x≠a g.z := g.left
  have bx : b g.x≠b g.z := g.right
  have corners (w) (hw : w ∈ D) (nw : c w≠c g.x) :
      (a w=a g.x ∧ b w=b g.z) ∨ (a w=a g.z ∧ b w=b g.x) := by
    have := avoid _ hw _ g.hx nw
    have := avoid _ hw _ g.hz (fun k => nw (k.trans one.symm))
    grind only
  have same (u) (hu : u ∈ D) (nu : c u≠c g.x) (v) (hv : v ∈ D)
      (nv : c v≠c g.x) (d : c u≠c v) : a u=a v ∧ b u=b v := by
    have := corners u hu nu
    have := corners v hv nv
    have := avoid u hu v hv d
    grind only
  have sz := same z hz n1 y hy ne n2
  have all (w) (hw : w ∈ D) (d : c w≠c g.x) : a w=a y ∧ b w=b y := by
    by_cases e : c w=c y
    · have p := same w hw d z hz n1 (fun f => n2 (f.symm.trans e))
      exact ⟨p.1.trans sz.1,p.2.trans sz.2⟩
    exact same w hw d y hy ne e
  refine ⟨y,hy,ne,all,fun w hw => ?_⟩
  by_cases d : c w=c g.x
  · exact avoid w hw y hy (fun e => ne (e.symm.trans d))
  exact Or.inl (all _ hw d).1

end OrderFour.Advance
