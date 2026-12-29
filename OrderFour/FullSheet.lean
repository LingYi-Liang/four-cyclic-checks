import OrderFour.ContrastClasses
import OrderFour.ParallelChange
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

variable {z0 : Fin p → Fin q → ι}

def Filled (t : Interior M A B D e P Q f π ρ j k) (i : ι)
    (z0 : Fin p → Fin q → ι) := ∀ u s, StateAt t i (z0 u s) u s

include g

theorem ManyColours.one_axis (full : Filled t i z0) (joint : Joint t x z) :
    Parallel (fun u s => contrast M e x z (f (z0 u s))) := by
  have ad : Additive (panel t i x z) := t.additive joint.hx joint.hz joint.left joint.right _
  have n : ((Q i).card:ℤ) ≠ 0 := by exact_mod_cast (card_pos.mpr (t.partition.sat i).nt).ne'
  have val (u s) : panel t i x z u s=((Q i).card:ℤ)*contrast M e x z (f (z0 u s)) :=
    g.full_value joint (full u s).1 (full u s).2.1 (full u s).2.2
  refine parallel_signs _ ?_ (fun u s => pair_values _ _ _ _ _)
  intro u v s w
  have h := ad u v s w
  rw [val,val,val,val,← mul_add,← mul_add] at h
  exact mul_left_cancel₀ n h

theorem ManyColours.horizontal_balance (pr : Primes p q) (full : Filled t i z0)
    {w : Fin q} (seen : Visible t (f (z0 0 s)) (f (z0 0 w))) :
    Balanced D (primary π j) := by
  have run : ColumnRun t i 0 (fun u => z0 u 0) := fun u => full u 0
  rcases g.horizontal pr run with three|⟨h,_⟩
  · have := pr.odd
    obtain ⟨x,z,pair,diff,ne⟩ := observed seen
    have line := (g.one_axis full pair).resolve_right (fun h => ne (h 0 s w))
    let a : Fin p := ⟨0,by omega⟩
    let b : Fin p := ⟨1,by omega⟩
    let c : Fin p := ⟨2,by omega⟩
    have d (l n : Fin p) (k : l≠n) :
        colour t.eq (f (z0 l 0))≠colour t.eq (f (z0 n 0)) := fun h => k (three.2 h)
    exact (diff (three_tones t.eq t.odd (d a b (by simp [a,b]))
      (d a c (by simp [a,c])) (d b c (by simp [b,c])) (line a b 0) (line a c 0))).elim
  exact h

/-- A completely filled panel has a constant line through the
origin. A joint comparison of the two sign splits rules out the
case in which both directions change. -/
theorem ManyColours.filled (pr : Primes p q) (full : Filled t i z0) :
    Move M A B D e P Q i π ρ j k := by
  have left : ColumnRun t i 0 (fun u => z0 u 0) := fun u => full u 0
  have right : RowRun t i 0 (z0 0) := full 0
  by_cases all : ∀ u v, colour t.eq (f (z0 u 0))=colour t.eq (f (z0 v 0))
  · exact g.constant_p left all
  by_cases eq : ∀ s w, colour t.eq (f (z0 0 s))=colour t.eq (f (z0 0 w))
  · exact g.constant_q right eq
  push Not at all eq
  obtain ⟨u,v,uv⟩ := all
  obtain ⟨s,w,sw⟩ := eq
  have n : u≠v := by rintro rfl;exact uv rfl
  have l : s≠w := by rintro rfl;exact sw rfl
  obtain ⟨h,seen⟩ := g.vertical pr right
  have b := g.horizontal_balance pr full (seen s w sw)
  have lp := relative_counts t (by rw [(left u).2.1];exact g.hx)
    (by rw [(left v).2.1];exact g.hx) (left v).2.1
    (t.near_p (Subset.refl D) (y:=f (z0 u 0)) (w:=f (z0 v 0)) (left u).2.2 (left v).2.2 n)
  have rq := relative_counts_q t (by rw [(right s).2.1];exact g.hx)
    (by rw [(right w).2.1];exact g.hx) (right w).2.1
    (t.near_q (Subset.refl D) (y:=f (z0 0 s)) (w:=f (z0 0 w)) (right s).2.2 (right w).2.2 l)
  obtain ⟨L,ln⟩ := polarity_sides t.eq t.odd g.many b lp uv
  obtain ⟨H,hn⟩ := polarity_sides t.eq t.odd g.many h rq sw
  obtain ⟨x,hx,z,hz,r,s',px,qx⟩ := crossed_classes pr.odd (Primes_bounds pr).2.1 L H ln hn
  rcases g.one_axis full (x:=x) (z:=z) ⟨hx,hz,px,qx⟩ with a|a
  · exact (r (polarity_eq.mpr (a u v 0))).elim
  exact (s' (polarity_eq.mpr (a 0 s w))).elim

theorem ManyColours.complete_table (pr : Primes p q)
    (l : ∀ u, g.row u=g.row 0) (r : ∀ s, g.col s=g.col 0) :
    Move M A B D e P Q i π ρ j k := by
  choose z h using fun u s => g.point u s ((l u).trans (g.home.trans (r s).symm))
  exact g.filled pr (z0:=z) h

end OrderFour.Advance
