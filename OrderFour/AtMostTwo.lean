import OrderFour.PreparedLine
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

variable [Fintype ι]

/-- The target wave itself is included. The restored case uses
only two-state changes on the indicated positions. -/
def NextMove (t : Interior M A B D e P Q f π ρ j k) (i : ι) :=
  Move M A B D e P Q i π ρ j k ∨
  (P i=D ∧ (PreparedLine M q b A B D e P Q (sameGroup t.dep j k D) i π j ∨ PreparedLine M p a A B D e P Q (sameGroup t.dep j k D) i ρ k))

theorem Interior.at_whole (p0 : Primes p q) (red : t.Reduced)
    (count : (palette t.eq D).card≤2) (gi : sameGroup t.dep j k D i) (pi : P i=D) :
    NextMove t i := by
  rcases t.whole_move p0 red count gi pi with direct|⟨x,z,v,⟨g⟩⟩
  · exact Or.inl direct
  exact Or.inr ⟨pi,v.prepare red pi g⟩

/-- A double whole position can be split. In a reduced group with
one or two colours, every whole position can be used in an odd
advance, possibly after restorations. When all positions are proper,
the argument applies to every position. -/
theorem Interior.at_most_two (p0 : Primes p q) (count : (palette t.eq D).card≤2)
    (gi : sameGroup t.dep j k D i) :
    (∃ u v, u≠v ∧ sameGroup t.dep j k D u ∧ sameGroup t.dep j k D v ∧ P u=D ∧ P v=D ∧
      ∃ r s, Switch M A B e D (Q u ∪ Q v) r s ∧
        half (Q u ∪ Q v) s false=Q u ∧ half (Q u ∪ Q v) s true=Q v) ∨
    (∃ m, sameGroup t.dep j k D m ∧ NextMove t m) := by
  by_cases red : t.Reduced
  · right
    by_cases full : ∃ m, sameGroup t.dep j k D m ∧ P m=D
    · obtain ⟨m,g,pm⟩ := full
      exact ⟨m,g,t.at_whole p0 red count g pm⟩
    push Not at full
    exact ⟨i,gi,Or.inl (t.singleton_move red count gi (full i gi) (fun m gm _ _ _ => full m gm))⟩
  unfold Interior.Reduced at red
  push Not at red
  obtain ⟨a,ga,pa,b,gb,pb,eq,diff⟩ := red
  obtain ⟨r,s,g,ra,rb,_⟩ := t.split ga pa gb pb eq diff
  exact Or.inl ⟨a,b,diff,ga,gb,pa,pb,r,s,g,ra,rb⟩

end OrderFour.Advance
