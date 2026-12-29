import OrderFour.FinalAxis
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Changes
variable {V U S : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

omit [NeZero N] in
theorem cross (flat : Flat A B F)
    (rat : F x y * star (F x w)=F z y * star (F z w)) :
    F x y * F z w=F x w * F z y := by
  calc
    _ = (F x y * star (F x w)) * (F x w * F z w) := by
      rw [show F x y * star (F x w) * (F x w * F z w) =
        F x y * F z w * (F x w * star (F x w)) by ring,flat.unit,mul_one]
    _ = _ := by
      rw [rat,show F z y * star (F z w) * (F x w * F z w) =
          F x w * F z y * (F z w * star (F z w)) by ring,flat.unit,mul_one]

omit [NeZero N] in
theorem join_rank (flat : Pairing A B F) (sub : R ⊆ D)
    (v : RankOne F D V) (t : RankOne F D W) (hy : y ∈ V) (hw : w ∈ W)
    (agree : ∀ x ∈ R, ∀ z ∈ R, F x y * star (F x w) = F z y * star (F z w)) :
    RankOne F R (V ∪ W) := by
  intro x hx z hz a ha b hb
  have rat : F x w * star (F z w) = F x y * star (F z y) := by
    have g := cross flat.row (agree x hx z hz)
    calc
      _ = (F x w * F z y) * (star (F z y)*star (F z w)) := by
        rw [← mul_assoc,mul_assoc (F x w),flat.row.unit,mul_one]
      _ = _ := by
        rw [← g,show F x y * F z w * (star (F z y)*star (F z w)) =
          F x y * star (F z y) * (F z w * star (F z w)) by ring,flat.row.unit,mul_one]
  have anchor (k) (hk : k ∈ V ∪ W) : F x k * star (F z k)=F x y * star (F z y) := by
    rcases mem_union.mp hk with l|l
    · exact proportional flat.col v.reverse l hy (sub hx) (sub hz)
    · exact (proportional flat.col t.reverse l hw (sub hx) (sub hz)).trans rat
  have h := cross flat.col ((anchor a ha).trans (anchor b hb).symm)
  exact h.trans (mul_comm _ _)

omit [NeZero N] in
theorem divide_rows (flat : Pairing A B F) (v : RankOne F D V) (w : RankOne F D W)
    (hy : y ∈ V) (hz : z ∈ W) (signs : UpToSign F D y z) :
    ∃ r, ∀ i, RankOne F (half D r i) (V ∪ W) := by
  obtain ⟨c,_,sign⟩ := signs
  let r := fun x => decide (F x y * star (F x z)=c)
  refine ⟨r,fun i => join_rank flat (filter_subset _ _) v w hy hz ?_⟩
  intro x hx u hu
  obtain ⟨mx,ex⟩ := mem_filter.mp hx
  obtain ⟨mu,eu⟩ := mem_filter.mp hu
  have equivalence : F x y * star (F x z)=c ↔ F u y * star (F u z)=c :=
    decide_eq_decide.mp (ex.trans eu.symm)
  by_cases h : F x y * star (F x z)=c
  · exact h.trans (equivalence.mp h).symm
  exact ((sign x mx).resolve_left h).trans
    ((sign u mu).resolve_left (fun t => h (equivalence.mpr t))).symm

end OrderFour.Advance
