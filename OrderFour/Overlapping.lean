import OrderFour.AtMostTwo
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast
variable [NeZero p]

variable {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {r : ℕ}
variable {S U V : Finset (ZMod N)}

omit [NeZero p] [NeZero N] in
theorem corr_parts {F : ZMod N → ZMod N → ℂ}
    (sp : Pairing A B F) (left : Saturated A B F R T) (right : Saturated A B F S U)
    (dj : Disjoint T U) (hy : y ∈ U) (hw : w ∈ T) :
    corr F (R ∩ S) y w=0 ∧ corr F (R \ S) y w=0 := by
  have zero := left.disjoint right sp.row dj hw hy
  have out := left.outside sp.row hw (right.cols hy) (disjoint_left.mp dj.symm hy)
  refine ⟨zero,?_⟩
  have un : R ∩ S ∪ R \ S = R := by
    ext x;simp only [mem_union,mem_inter,mem_sdiff];tauto
  have dis : Disjoint (R ∩ S) (R \ S) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 (mem_inter.mp hu).2
  unfold corr at *
  rw [← un,sum_union dis,zero,zero_add] at out
  exact out

theorem balance_piece (h : Aligned M q b r R π j y w)
    (sub : V ⊆ R) (same : ∀ x ∈ V, ∀ z ∈ V, colour h.eq x=colour h.eq z)
    (zero : corr (twisted (shearPhase e)) V y w=0) :
    Balanced V (fun x => digitsOf π x j.rev.val) := by
  rcases V.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · intro i k; simp
  have a : Aligned M q b r V π j y w :=
    { h with rows := fun _ hu _ hv => h.rows _ (sub hu) _ (sub hv) }
  apply equal_plain (a.uniform ⟨x,hx⟩ zero) (sign_nonzero e M x y w)
  intro z hz
  rw [same_sign h.eq e (same _ hz _ hx),same_sign h.eq e (same _ hz _ hx)]

theorem both_pieces (h : Aligned M q b r R π j y w)
    (sp : Spectral A B) (left : Saturated A B (twisted (shearPhase e)) R T)
    (right : Saturated A B (twisted (shearPhase e)) S U)
    (dj : Disjoint T U) (hy : y ∈ U) (hw : w ∈ T)
    (one : ∀ x ∈ R ∩ S, ∀ z ∈ R ∩ S, colour h.eq x=colour h.eq z)
    (two : ∀ x ∈ R \ S, ∀ z ∈ R \ S, colour h.eq x=colour h.eq z) :
    Balanced (R ∩ S) (fun x => digitsOf π x j.rev.val) ∧
      Balanced (R \ S) (fun x => digitsOf π x j.rev.val) := by
  have old := corr_parts (Pairing.signed sp h.eq e) left right dj hy hw
  exact ⟨balance_piece h inter_subset_left one old.1,balance_piece h sdiff_subset two old.2⟩

end OrderFour.Advance
