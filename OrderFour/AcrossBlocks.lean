import OrderFour.Rebase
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


variable {l n : ι} (hp : 2<p) (hq : 2<q)


open Changes
variable (g : OppositeBlocks t i) (red : t.Reduced) (pr : Primes p q)

omit [NeZero N] [Fintype ι] in
theorem matching_corner {H : Fin p → Fin q → ℤ} (shape : Diagonal H)
    (nz : H 0 0≠0) (l : H u 0=0) (r : H 0 s=0) : H u s≠0 := by
  obtain ⟨a,b,_,_,h⟩ := shape
  rw [h] at nz l r ⊢
  split_ifs at * <;> grind

omit [NeZero N] [Fintype ι] in
theorem matching_edge {H : Fin p → Fin q → ℤ} (shape : Diagonal H)
    (nz : H 0 0≠0) (l : H u 0≠0) : H u 0=H 0 0 := by
  obtain ⟨a,b,_,_,h⟩ := shape
  have f (x) (ne : H x 0≠0) : a x=b 0 := by
    by_contra t;exact ne (by rw [h,if_neg t])
  rw [h,h,f u l,f 0 nz]

include g red

omit red in
theorem OppositeBlocks.off_exists :
    ∃ u s, g.H u 0=0 ∧ g.H 0 s=0 := by
  obtain ⟨a,b,va,vb,h⟩ := g.diag
  obtain ⟨u,hu⟩ := onto_bool va (!(b 0))
  obtain ⟨s,hs⟩ := onto_bool vb (!(a 0))
  exact ⟨u,s,by simp [h,hu,hs]⟩

theorem OppositeBlocks.off (l : g.H u 0=0) (r : g.H 0 s=0) : Corners t i u s := by
  have nz := g.base red
  have miss (a b) (zero : g.H a b=0) (m) (gm : sameGroup t.dep j k D m)
      (eq : t.key m=location t i a b) : P m≠P i := by
    intro pi
    have pos := (g.data.at_same gm pi).positive red
    rw [eq] at pos
    exact pos ((g.scale a b).trans (by rw [zero,mul_zero]))
  exact ⟨red,g.data.group,g.proper,g.none,by rintro rfl;exact nz l,
    by rintro rfl;exact nz r,g.at_label red (matching_corner g.diag nz l r),
    miss u 0 l,miss 0 s r⟩

include pr in
theorem OppositeBlocks.middle (l : g.H u 0=0) (r : g.H 0 s=0) :
    ∃ a b, sameGroup t.dep j k D a ∧ sameGroup t.dep j k D b ∧
      t.key a=location t i u 0 ∧ t.key b=location t i 0 s ∧
      g.x ∈ P a ∧ P a=P b ∧ (P a).card=(P i).card := by
  have c := g.off red l r
  have rich := (g.rich c pr.odd (pr.odd.trans pr.lt)).1
  exact c.equal_size pr.odd (pr.odd.trans pr.lt) g.data.hx g.data.hz g.diff rich

theorem projected_binary (v : Fin p) (bad : g.H v 0=0)
    (ga : sameGroup t.dep j k D m) (e : t.key m=location t i v 0) (mx : g.x ∈ P m) :
    g.z ∉ P m := by
  intro mz
  have le := g.data.contained ga mx mz
  have eq := g.fixed _ ga le _ _ e
  obtain ⟨_,s,_,h⟩ := g.off_exists
  exact (g.off red bad h).missP m ga e eq

end OrderFour.Advance
