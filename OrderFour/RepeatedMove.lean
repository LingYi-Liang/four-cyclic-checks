import OrderFour.ParallelMove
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

include g

theorem ManyColours.repeated_p (pr : Primes p q)
    {r : Fin p → ι} (run : ColumnRun t i 0 r)
    (bal : Balanced D (primary π j)) {u v : Fin p}
    (diff : colour t.eq (f (r u))≠colour t.eq (f (r v)))
    (seen : Visible t (f (r u)) (f (r v))) : Candidate t := by
  by_cases h : ∀ s, g.col s=g.col 0
  · have full (k : Fin p) : g.row k=g.row 0 := by
      have occ : Present t (location t i k 0) := ⟨r k,run k⟩
      exact ((g.present _ _).mp occ).trans g.home.symm
    exact Or.inr ⟨i,g.group,Or.inl (Or.inl (g.complete_table pr full h))⟩
  push Not at h
  obtain ⟨s,miss⟩ := h
  have nz : 0≠s := by rintro rfl;exact miss rfl
  have ne : u≠v := by rintro rfl;exact diff rfl
  have a : StateAt t i (r u) u 0 := run u
  have b : StateAt t i (r v) v 0 := run v
  have values := relative_counts t (by rw [a.2.1];exact g.hx)
    (by rw [b.2.1];exact g.hx) b.2.1
    (t.near_p (Subset.refl D) (y:=f (r u)) (w:=f (r v)) a.2.2 b.2.2 ne)
  have twin := (g.vacant_p a b miss).twin_p pr (perpendicular_q a nz)
    (perpendicular_q b nz) bal values diff seen
  exact g.prepare_p pr a b ne twin


theorem ManyColours.repeated_q (pr : Primes p q)
    {r : Fin q → ι} (run : RowRun t i 0 r)
    (bal : Balanced D (primary ρ k)) {u v : Fin q}
    (diff : colour t.eq (f (r u))≠colour t.eq (f (r v)))
    (seen : Visible t (f (r u)) (f (r v))) : Candidate t := by
  by_cases h : ∀ s, g.row s=g.row 0
  · have full (k : Fin q) : g.col k=g.col 0 := by
      have occ : Present t (location t i 0 k) := ⟨r k,run k⟩
      exact ((g.present _ _).mp occ).symm.trans g.home
    exact Or.inr ⟨i,g.group,Or.inl (Or.inl (g.complete_table pr h full))⟩
  push Not at h
  obtain ⟨s,miss⟩ := h
  have nz : 0≠s := by rintro rfl;exact miss rfl
  have ne : u≠v := by rintro rfl;exact diff rfl
  have a : StateAt t i (r u) 0 u := run u
  have b : StateAt t i (r v) 0 v := run v
  have values := relative_counts_q t (by rw [a.2.1];exact g.hx)
    (by rw [b.2.1];exact g.hx) b.2.1
    (t.near_q (Subset.refl D) (y:=f (r u)) (w:=f (r v)) a.2.2 b.2.2 ne)
  have twin := (g.vacant_q a b miss).twin_q pr (perpendicular_p a nz)
    (perpendicular_p b nz) bal values diff seen
  exact g.prepare_q pr a b ne twin

end OrderFour.Advance
