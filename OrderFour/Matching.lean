import OrderFour.HalfPeaks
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



variable {a0} (W₀ : Window a0 l n) (pr : Primes p q)
include W₀

include pr

theorem Window.wrong_left (out : colour t.eq (f l)∉palette t.eq (Q m)) :
    ¬Balanced D (primary π j) ∧ colour t.eq (f n)∉palette t.eq (Q m) := by
  apply W₀.wrong pr.odd (pr.odd.trans pr.lt) out
    (fun a => a0.test_p W₀.left (filter_subset _ _) (W₀.gate.rows a))
    (fun a => a0.test_q W₀.right (filter_subset _ _) (W₀.gate.rows a))
  intro a x hx z hz dx dz
  obtain ⟨mx,ax⟩ := mem_filter.mp hx
  obtain ⟨mz,az⟩ := mem_filter.mp hz
  exact W₀.invisible pr ⟨mx,mz,dx,dz⟩ (ax.trans az.symm) (Or.inl out)

theorem Window.wrong_right (out : colour t.eq (f n)∉palette t.eq (Q m)) :
    ¬Balanced D (primary ρ k) ∧ colour t.eq (f l)∉palette t.eq (Q m) := by
  apply W₀.wrong (pr.odd.trans pr.lt) pr.odd out
    (fun a => a0.test_q W₀.right (filter_subset _ _) (W₀.gate.rows a))
    (fun a => a0.test_p W₀.left (filter_subset _ _) (W₀.gate.rows a))
  intro a x hx z hz dx dz
  obtain ⟨mx,ax⟩ := mem_filter.mp hx
  obtain ⟨mz,az⟩ := mem_filter.mp hz
  exact W₀.invisible pr ⟨mx,mz,dz,dx⟩ (ax.trans az.symm) (Or.inr out)

theorem Window.if_wrong (unbal : ¬Balanced D (primary π j))
    (pair : Joint t x z) (ne : colour t.eq x≠colour t.eq z) :
    contrast M e x z (f l)= -contrast M e x z (f n) := by
  have wrong : colour t.eq (f l)∉palette t.eq (Q m) :=
    fun inSet => unbal ((a0.whole_p W₀.left).equal t.eq inSet)
  exact W₀.across pr pair (fun same => ne (W₀.invisible pr pair same (Or.inl wrong)))

omit W₀ in
include blocks in
theorem DoublePattern.if_wrong (unbal : ¬Balanced D (primary π j)) : Opposite g := by
  intro u v s w l n a b diff x z pair ne
  have us := a.cell g
  have vw := b.cell g
  have uw : g.row u≠g.col w := by rw [← vw];exact diff
  have vs : g.row v≠g.col s := by rw [← us];exact diff.symm
  by_cases u0 : occupied t i v s
  · obtain ⟨m,gm,key⟩ := u0
    have open' : OpenCorner g m v u s w := ⟨gm,key,vs,us,vw⟩
    obtain ⟨window⟩ := open'.window pr a b
    exact window.if_wrong pr unbal pair ne
  obtain ⟨m,gm,key⟩ := (blocks.exact pr uw vw us).mpr u0
  have open' : OpenCorner g m u v w s := ⟨gm,key,uw,vw,us⟩
  obtain ⟨window⟩ := open'.window pr b a
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm,window.if_wrong pr unbal pair ne,neg_add_cancel])

include blocks in
theorem Window.matches :
    colour t.eq (f l) ∈ palette t.eq (Q m) ∧ colour t.eq (f n) ∈ palette t.eq (Q m) ∧
      colour t.eq (f l)≠colour t.eq (f n) := by
  obtain ⟨x,z,pair,diff,ne⟩ := W₀.crossing pr
  have left : colour t.eq (f l) ∈ palette t.eq (Q m) := by
    by_contra no
    have un := (W₀.wrong_left pr no).1
    exact un (Opposite.uniform_p blocks (blocks.if_wrong pr un) pr pair ne)
  have right : colour t.eq (f n) ∈ palette t.eq (Q m) :=
    Classical.byContradiction fun no => (W₀.wrong_right pr no).2 left
  refine ⟨left,right,fun same => ?_⟩
  have e0 := W₀.across pr pair diff
  have h := (compare_sign (M:=M) (e:=e) (x:=x) (y:=z) (f l) (f n)).mpr
    (show score e M (f l) (f n) x=score e M (f l) (f n) z by
      rw [same_label_score t.eq e same,same_label_score t.eq e same])
  have := pair_values x z (f n) M e
  omega

end OrderFour.Advance
