import OrderFour.PickOutputs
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

variable {g} (aux : Extra g s n x y)

/-- An actual complete line of saturated whole rectangles available
after restoring pairs in the current partition. The column supports
for different letters are disjoint and the origin uses the specified
column support. The original wave may be one half of a restoration. -/
def RestoredLine (t : Interior M A B D e P Q f π ρ j k) (i : ι) :=
  ∃ W, Nonempty (Band A B D D W M q b e π j) ∧
    (∃ l, (part π W j l) ⊆ Q i) ∧
    ∀ l, Available M A B D e P Q (sameGroup t.dep j k D) (part π W j l)

include g red pr in
theorem OppositeBlocks.prepared : RestoredLine t i := by
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  obtain ⟨s,n,x,y,ex⟩ := g.extra red pr
  choose U ok using ex.offer_all red pr
  choose rep mem using fun i => (ok i).sat.nt
  let W := univ.biUnion U
  have same (a) (ha : a ∈ W) (b) (hb : b ∈ W) : colour t.eq a=colour t.eq b := by
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp ha
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hb
    exact three_labels t.eq t.odd g.diff ex.colours.1 ex.colours.2
      (((ok u).first a hu).trans ((ok v).first b hv).symm)
      (((ok u).second a hu).trans ((ok v).second b hv).symm)
  have pos (u : Fin p) (w) (hw : w ∈ U u) :
      (w.val:ZMod (index p q j k))=t.key i+u.val •
        (↑(index p q j k/p):ZMod (index p q j k)) := by
    simpa only [location,Fin.val_zero,zero_smul,add_zero] using (ok u).label w hw
  have left (x) (hx : x ∈ D) (z) (hz : z ∈ D) :=
    common_prefix π t.first j.rev.isLt.le (t.parent hx hz).1
  have other (x) (hx : x ∈ D) (z) (hz : z ∈ D) : Same q (b-(k.val+1)) x z :=
    (t.parent hx hz).2.before (by rw [Fin.val_rev])
  obtain ⟨line,τ,match'⟩ :=
    realize (M:=M) (b:=b) (m:=k.val+1) (n:=index p q j k) (Q:=U) t.hp t.cop rfl π
      Subset.rfl left other id mem pos (fun i => (ok i).sat) (vertical_one_column t.eq t.odd same)
  refine ⟨W,⟨line⟩,⟨τ 0,?_⟩,?_⟩
  · exact (subset_of_eq (match' 0).symm).trans ((ok 0).start rfl)
  intro l
  obtain ⟨m,rfl⟩ := τ.surjective l
  change Available M A B D e P Q (sameGroup t.dep j k D) (part π (univ.biUnion fun k => U (id k)) j (τ m))
  rw [← match']
  exact (ok m).member

theorem Interior.no_whole (pr : Primes p q) (gi : sameGroup t.dep j k D i)
    (free : ∀ m, sameGroup t.dep j k D m → P m≠D) :
    ∃ m, sameGroup t.dep j k D m ∧
      (Move M A B D e P Q m π ρ j k ∨ RestoredLine t m) := by
  obtain ⟨m,h,option⟩ := t.only_proper pr gi free
  refine ⟨m,h,?_⟩
  rcases option with step|g0
  · exact Or.inl step
  exact Or.inr ((Classical.choice g0).prepared (fun i g eq => (free i g eq).elim) pr)

end OrderFour.Advance
