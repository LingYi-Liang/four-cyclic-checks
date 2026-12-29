import OrderFour.OccupiedComparison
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

variable {l n : ι}
include g

variable {u v : Fin p} {s : Fin q}

theorem ManyColours.vacant_p (a : StateAt t i l u 0) (b : StateAt t i n v 0)
    (miss : g.col s≠g.col 0) :
    EmptyComparison g l n (location t i u s) (location t i v s) := by
  have ca := (g.present _ _).mp (show Present t (location t i u 0) from ⟨l,a⟩)
  have cb := (g.present _ _).mp (show Present t (location t i v 0) from ⟨n,b⟩)
  refine ⟨a.1,a.2.1,b.1,b.2.1,?_,?_,delta_p a b s⟩
  · exact fun h => miss (((g.present _ _).mp h).symm.trans ca)
  exact fun h => miss (((g.present _ _).mp h).symm.trans cb)

theorem ManyColours.provide_p (pr : Primes p q)
    (a : StateAt t i l u 0) (b : StateAt t i n v 0) (ne : u≠v) (d : Twin t l n)
    (s : Fin q) : Supply t l (location t i u s) (s=0) := by
  by_cases miss : g.col s=g.col 0
  · have left : Present t (location t i u s) := (g.present _ _).mpr (by
      rw [miss];exact (g.present _ _).mp (show Present t (location t i u 0) from ⟨l,a⟩))
    have right : Present t (location t i v s) := (g.present _ _).mpr (by
      rw [miss];exact (g.present _ _).mp (show Present t (location t i v 0) from ⟨n,b⟩))
    exact g.supply a.1 a.2.1 b.1 b.2.1 left right (delta_p a b s) d (by rintro rfl;exact a.2.2)
  have nz : 0≠s := by rintro rfl;exact miss rfl
  obtain ⟨T,m,sat,hit⟩ := (g.vacant_p a b miss).restore pr.odd (pr.odd.trans pr.lt)
    (α:=primary π j) (β:=primary ρ k) (fun _ h _ k r s => ⟨h,k,r,s⟩)
    (perpendicular_q a nz) (along_p ne.symm) d
  exact ⟨T,m,sat,hit,fun h => (nz h.symm).elim⟩

theorem ManyColours.prepare_p (pr : Primes p q)
    (a0 : StateAt t i l u 0) (b0 : StateAt t i n v 0) (ne : u≠v) (d : Twin t l n) :
    Candidate t := by
  refine Or.inr ⟨l,a0.1,Or.inl (Or.inr ⟨a0.2.1,Or.inr ?_⟩)⟩
  refine prepare_colour (m:=j.val+1) (L:=t.key l) t l t.hq t.cop.symm ρ k
    (mul_comm _ _) ?_ ?_ ?_
  · exact fun _ hx _ hz => common_prefix ρ t.second k.rev.isLt.le (t.parent hx hz).2
  · exact fun _ hx _ hz => (t.parent hx hz).1.before (by rw [Fin.val_rev])
  intro s
  obtain ⟨T,avail,sat,hit,new⟩ := g.provide_p pr a0 b0 ne d s
  refine ⟨T,avail,sat,fun y hy => ?_,new⟩
  rw [a0.2.2]
  simpa only [location,Fin.val_zero,zero_smul,add_zero] using hit y hy


variable {u v : Fin q} {s : Fin p}

theorem ManyColours.vacant_q (a : StateAt t i l 0 u) (b : StateAt t i n 0 v)
    (miss : g.row s≠g.row 0) :
    EmptyComparison g l n (location t i s u) (location t i s v) := by
  have ca := (g.present _ _).mp (show Present t (location t i 0 u) from ⟨l,a⟩)
  have cb := (g.present _ _).mp (show Present t (location t i 0 v) from ⟨n,b⟩)
  refine ⟨a.1,a.2.1,b.1,b.2.1,?_,?_,delta_q a b s⟩
  · exact fun h => miss (((g.present _ _).mp h).trans ca.symm)
  exact fun h => miss (((g.present _ _).mp h).trans cb.symm)

theorem ManyColours.provide_q (pr : Primes p q)
    (a : StateAt t i l 0 u) (b : StateAt t i n 0 v) (ne : u≠v) (d : Twin t l n)
    (s : Fin p) : Supply t l (location t i s u) (s=0) := by
  by_cases miss : g.row s=g.row 0
  · have left : Present t (location t i s u) := (g.present _ _).mpr (by
      rw [miss];exact (g.present _ _).mp (show Present t (location t i 0 u) from ⟨l,a⟩))
    have right : Present t (location t i s v) := (g.present _ _).mpr (by
      rw [miss];exact (g.present _ _).mp (show Present t (location t i 0 v) from ⟨n,b⟩))
    exact g.supply a.1 a.2.1 b.1 b.2.1 left right (delta_q a b s) d (by rintro rfl;exact a.2.2)
  have nz : 0≠s := by rintro rfl;exact miss rfl
  obtain ⟨T,m,sat,hit⟩ := (g.vacant_q a b miss).restore (pr.odd.trans pr.lt) pr.odd
    (α:=primary ρ k) (β:=primary π j) (fun _ h _ k r s => ⟨h,k,s,r⟩)
    (perpendicular_p a nz) (along_q ne.symm) d
  exact ⟨T,m,sat,hit,fun h => (nz h.symm).elim⟩

theorem ManyColours.prepare_q (pr : Primes p q)
    (a0 : StateAt t i l 0 u) (b0 : StateAt t i n 0 v) (ne : u≠v) (d : Twin t l n) :
    Candidate t := by
  refine Or.inr ⟨l,a0.1,Or.inl (Or.inr ⟨a0.2.1,Or.inl ?_⟩)⟩
  refine prepare_colour (m:=k.val+1) (L:=t.key l) t l t.hp t.cop π j
    rfl ?_ ?_ ?_
  · exact fun _ hx _ hz => common_prefix π t.first j.rev.isLt.le (t.parent hx hz).1
  · exact fun _ hx _ hz => (t.parent hx hz).2.before (by rw [Fin.val_rev])
  intro s
  obtain ⟨T,avail,sat,hit,new⟩ := g.provide_q pr a0 b0 ne d s
  refine ⟨T,avail,sat,fun y hy => ?_,new⟩
  rw [a0.2.2]
  simp only [location,Fin.val_zero,zero_smul,add_zero]
  rw [add_right_comm]
  exact hit y hy

end OrderFour.Advance
