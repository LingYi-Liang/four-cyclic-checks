import OrderFour.Offered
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






open Changes
variable {t} {r s : ZMod N → Bool}

def PreparedLine (M q b : ℕ) (A B D : Finset (ZMod N)) (e : Bool)
    (P Q : ι → Finset (ZMod N)) (good : ι → Prop) (i : ι) (π : ZMod N →+* ZMod (p^a)) (j : Fin a) :=
  ∃ W, Nonempty (Band A B D D W M q b e π j) ∧
    (∃ k, Q i=part π W j k) ∧ ∀ k, Available M A B D e P Q good (part π W j k)

omit [NeZero p] [NeZero q] in
theorem ready {L : ZMod (index p q j k)} (t : Interior M A B D e P Q f π ρ j k)
    (i : ι) (x z : ZMod N) {m a' b' p' q' : ℕ} [NeZero p']
    (hp : p'.Prime) (co : Nat.Coprime p' q')
    (π' : ZMod N →+* ZMod (p'^a')) (j' : Fin a')
    (size : index p q j k = p'^(j'.val+1)*q'^m)
    (left : ∀ x ∈ D, ∀ y ∈ D, prefixOf (digitsOf π' x) j'.rev.val =
      prefixOf (digitsOf π' y) j'.rev.val)
    (other : ∀ x ∈ D, ∀ y ∈ D, Same q' (b'-m) x y)
    (sg : RankOne (vertical M e) D (matchedSet t i x z))
    (choice : ∀ a : Fin p', ∃ U, Offered t i x z (L+a.val •
      (↑(index p q j k/p'):ZMod (index p q j k))) U ∧ (a=0 → U=Q i)) :
    PreparedLine M q' b' A B D e P Q (sameGroup t.dep j k D) i π' j' := by
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  choose U ok first using choice
  choose rep mem using fun i => (ok i).2.1.nt
  have sat (i) := (ok i).2.1
  have loc (i) := (ok i).2.2.2
  have sub : univ.biUnion U ⊆ matchedSet t i x z := by
    intro y hy
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
    exact (ok i).2.2.1 h
  have rank : RankOne (vertical M e) D (univ.biUnion U) :=
    fun _ hx _ hz _ hy _ hw => sg _ hx _ hz _ (sub hy) _ (sub hw)
  obtain ⟨line,τ,match'⟩ := realize (Q:=U) (b:=b') hp co size π' Subset.rfl
    left other id mem loc sat rank
  refine ⟨_,⟨line⟩,⟨τ 0,(first 0 rfl).symm.trans (match' 0)⟩,?_⟩
  intro i
  obtain ⟨u,rfl⟩ := τ.surjective i
  rw [← match']
  exact (ok u).1

variable [Fintype ι]

theorem Witness.prepare (v : Witness t i x z) (red : t.Reduced) (full : P i=D)
    (g : Restoration t i x z) :
    PreparedLine M q b A B D e P Q (sameGroup t.dep j k D) i π j ∨ PreparedLine M p a A B D e P Q (sameGroup t.dep j k D) i ρ k := by
  have sg := v.compatible
  rw [full] at sg
  rcases v.offered_line red full g with p0|q0
  · left
    refine ready (m:=k.val+1) (L:=t.key i) t i x z t.hp t.cop π j rfl ?_ ?_ sg ?_
    · exact fun _ hx _ hz => common_prefix π t.first j.rev.isLt.le (t.parent hx hz).1
    · exact fun _ hx _ hz => (t.parent hx hz).2.before (by rw [Fin.val_rev])
    · simpa only [location,Fin.val_zero,zero_smul,add_zero] using p0
  · right
    refine ready (m:=j.val+1) (L:=t.key i) t i x z t.hq t.cop.symm ρ k
      (mul_comm _ _) ?_ ?_ sg ?_
    · exact fun _ hx _ hz => common_prefix ρ t.second k.rev.isLt.le (t.parent hx hz).2
    · exact fun _ hx _ hz => (t.parent hx hz).1.before (by rw [Fin.val_rev])
    · simpa only [location,Fin.val_zero,zero_smul,add_zero] using q0

end OrderFour.Advance
