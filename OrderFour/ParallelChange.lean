import OrderFour.VisibleHalf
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

variable {L L' : ZMod (index p q j k)} {l n : ι}


variable (pair : Joint t x z)

open scoped Classical

def Detected (t : Interior M A B D e P Q f π ρ j k) (y w : ZMod N) (x z : ZMod N) :=
  Joint t x z ∧ colour t.eq x≠colour t.eq z ∧
    contrast M e x z y≠contrast M e x z w

omit [Fintype ι] in
theorem observed (vis : Visible t y w) : ∃ x z, Detected t y w x z := by
  obtain ⟨x,hx,z,hz,a,b,d⟩ := vis
  refine ⟨x,z,⟨hx,hz,a,b⟩,?_,d⟩
  intro e
  apply d
  rw [contrast,contrast,same_sign t.eq _ e,same_sign t.eq _ e,sign_square,sign_square]

include g

theorem ManyColours.p_halves {r : Fin p → ι} (run : ColumnRun t i 0 r)
    {u v : Fin p} (seen : Visible t (f (r u)) (f (r v))) :
    ∃ x z, Detected t (f (r u)) (f (r v)) x z ∧
      ∀ s, g.col s≠g.col 0 →
        (Carries t x z (location t i u s) ∧ t.coeff x z (location t i v s)=0) ∨
        (Carries t x z (location t i v s) ∧ t.coeff x z (location t i u s)=0) := by
  obtain ⟨x,z,det⟩ := observed seen
  have edge := det.1
  have filled (a : Fin p) : g.row a=g.col 0 :=
    (g.present a 0).mp ⟨r a,(run a).1,(run a).2⟩
  refine ⟨x,z,det,fun s empty => ?_⟩
  have miss (a : Fin p) : ¬Present t (location t i a s) :=
    fun h => empty (((g.present _ _).mp h).symm.trans (filled _))
  apply g.across edge (run u).1 (run u).2.1 (run v).1 (run v).2.1 det.2.2 (miss u) (miss v)
  rw [(run u).2.2,(run v).2.2]
  have ad : Additive (panel t i x z) := t.additive edge.hx edge.hz edge.left edge.right _
  have a := ad u v 0 s
  change panel t i x z u 0-panel t i x z v 0=panel t i x z u s-panel t i x z v s
  omega

theorem ManyColours.q_halves {r : Fin q → ι} (run : RowRun t i 0 r)
    {u v : Fin q} (seen : Visible t (f (r u)) (f (r v))) :
    ∃ x z, Detected t (f (r u)) (f (r v)) x z ∧
      ∀ s, g.row s≠g.row 0 →
        (Carries t x z (location t i s u) ∧ t.coeff x z (location t i s v)=0) ∨
        (Carries t x z (location t i s v) ∧ t.coeff x z (location t i s u)=0) := by
  obtain ⟨x,z,det⟩ := observed seen
  have edge := det.1
  have filled (a : Fin q) : g.row 0=g.col a :=
    (g.present 0 a).mp ⟨r a,(run a).1,(run a).2⟩
  refine ⟨x,z,det,fun s empty => ?_⟩
  have miss (a : Fin q) : ¬Present t (location t i s a) :=
    fun h => empty (((g.present _ _).mp h).trans (filled _).symm)
  apply g.across edge (run u).1 (run u).2.1 (run v).1 (run v).2.1 det.2.2 (miss u) (miss v)
  rw [(run u).2.2,(run v).2.2]
  exact Ternary.two_columns (show Additive (panel t i x z) from
    t.additive edge.hx edge.hz edge.left edge.right _) u v 0 s

end OrderFour.Advance
