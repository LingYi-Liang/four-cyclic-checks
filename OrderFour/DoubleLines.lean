import OrderFour.MatchedGrid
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


omit [Fintype ι] [NeZero p] [NeZero q] in
theorem prepare_colour {L : ZMod (index p q j k)} (t : Interior M A B D e P Q f π ρ j k)
    (i : ι) {m a' b' p' q' : ℕ} [NeZero p']
    (hp : p'.Prime) (co : Nat.Coprime p' q')
    (π' : ZMod N →+* ZMod (p'^a')) (j' : Fin a')
    (size : index p q j k = p'^(j'.val+1)*q'^m)
    (left : ∀ x ∈ D, ∀ y ∈ D, prefixOf (digitsOf π' x) j'.rev.val =
      prefixOf (digitsOf π' y) j'.rev.val)
    (other : ∀ x ∈ D, ∀ y ∈ D, Same q' (b'-m) x y)
    (choice : ∀ a : Fin p', ∃ U, Available M A B D e P Q (sameGroup t.dep j k D) U ∧
       Saturated A B (twisted (shearPhase e)) D U ∧
       (∀ y ∈ U, colour t.eq y=colour t.eq (f i) ∧ (y.val:ZMod (index p q j k))=
         L+a.val • (↑(index p q j k/p'):ZMod (index p q j k))) ∧
       (a=0 → U=Q i)) :
    PreparedLine M q' b' A B D e P Q (sameGroup t.dep j k D) i π' j' := by
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  choose U avail sat mem first using choice
  choose rep occ using fun i => (sat i).nt
  have fixed (y) (hy : y ∈ univ.biUnion U) : colour t.eq y=colour t.eq (f i) := by
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hy
    exact (mem a y ha).1
  have rank : RankOne (vertical M e) D (univ.biUnion U) :=
    vertical_one_column t.eq t.odd (fun _ hy _ hw => (fixed _ hy).trans (fixed _ hw).symm)
  obtain ⟨line,τ,match'⟩ := realize (Q:=U) (b:=b') (L:=L) hp co size π' Subset.rfl
    left other id occ (fun i y h => (mem i y h).2) sat rank
  refine ⟨_,⟨line⟩,⟨τ 0,(first 0 rfl).symm.trans (match' 0)⟩,?_⟩
  intro a
  obtain ⟨v,rfl⟩ := τ.surjective a
  rw [← match']
  exact avail v

include blocks pr
theorem DoublePattern.prepare :
    PreparedLine M q b A B D e P Q (sameGroup t.dep j k D) i π j ∨ PreparedLine M p a A B D e P Q (sameGroup t.dep j k D) i ρ k := by
  rcases blocks.ray pr with l|r
  · left
    refine prepare_colour (m:=k.val+1) (L:=t.key i) t i t.hp t.cop π j rfl ?_ ?_ ?_
    · exact fun _ hx _ hz => common_prefix π t.first j.rev.isLt.le (t.parent hx hz).1
    · exact fun _ hx _ hz => (t.parent hx hz).2.before (by rw [Fin.val_rev])
    intro u
    obtain ⟨T,mem,sat,key,f⟩ := blocks.select pr (l u)
    exact ⟨T,mem,sat,fun y hy => by
      simpa only [location,Fin.val_zero,zero_smul,add_zero] using key _ hy,fun hu => f hu rfl⟩
  · right
    refine prepare_colour (m:=j.val+1) (L:=t.key i) t i t.hq t.cop.symm ρ k
      (mul_comm _ _) ?_ ?_ ?_
    · exact fun _ hx _ hz => common_prefix ρ t.second k.rev.isLt.le (t.parent hx hz).2
    · exact fun _ hx _ hz => (t.parent hx hz).1.before (by rw [Fin.val_rev])
    intro s
    obtain ⟨T,mem,sat,key,f⟩ := blocks.select pr (r s)
    exact ⟨T,mem,sat,fun y hy => by
      simpa only [location,Fin.val_zero,zero_smul,add_zero] using key _ hy,f rfl⟩

theorem DoublePattern.progress : Candidate t :=
  Or.inr ⟨i,g.group,Or.inl (Or.inr ⟨g.full,blocks.prepare pr⟩)⟩

end OrderFour.Advance
