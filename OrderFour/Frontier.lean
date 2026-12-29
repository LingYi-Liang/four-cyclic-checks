import OrderFour.EvenParent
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

def SplitHere (t : Interior M A B D e P Q f π ρ j k) :=
  ∃ u v, u≠v ∧ sameGroup t.dep j k D u ∧ sameGroup t.dep j k D v ∧ P u=D ∧ P v=D ∧
    ∃ r s, Switch M A B e D (Q u ∪ Q v) r s ∧
      half (Q u ∪ Q v) s false=Q u ∧ half (Q u ∪ Q v) s true=Q v

def Candidate (t : Interior M A B D e P Q f π ρ j k) :=
  SplitHere t ∨ ∃ m, sameGroup t.dep j k D m ∧ (NextMove t m ∨ RestoredLine t m)

/-- The unresolved whole-wave groups. The group is reduced and
contains a whole wave. Both next digits vary. At the chosen label
the Boolean row and column functions describe the whole positions
on the entire translated table. -/
structure ManyColours (t : Interior M A B D e P Q f π ρ j k) (i : ι) where
  reduced : t.Reduced
  many : 2 < (palette t.eq D).card
  group : sameGroup t.dep j k D i
  full : P i=D
  even : 2 ∣ D.card
  x : ZMod N
  z : ZMod N
  hx : x ∈ D
  hz : z ∈ D
  left : digitsOf π x j.rev.val≠digitsOf π z j.rev.val
  right : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val
  row : Fin p → Bool
  col : Fin q → Bool
  whereWhole : ∀ u v, fullAt D P f (location t i u v) ↔ row u=col v

theorem Interior.frontier (pr : Primes p q) (gi : sameGroup t.dep j k D i)
    (colourLaw : ∀ m, 2 < (palette t.eq (P m)).card → 2 ∣ (P m).card) :
    Candidate t ∨ ∃ m, Nonempty (ManyColours t m) := by
  by_cases sm : (palette t.eq D).card ≤ 2
  · rcases t.at_most_two pr sm gi with double | ⟨m,gm,done⟩
    · exact Or.inl (Or.inl double)
    exact Or.inl (Or.inr ⟨m,gm,Or.inl done⟩)
  by_cases red : t.Reduced
  case neg =>
    unfold Interior.Reduced at red
    push Not at red
    obtain ⟨a,ga,pa,b,gb,pb,eq,diff⟩ := red
    obtain ⟨r,s,g,ra,rb,_⟩ := t.split ga pa gb pb eq diff
    exact Or.inl (Or.inl ⟨a,b,diff,ga,gb,pa,pb,r,s,g,ra,rb⟩)
  by_cases full : ∃ m, sameGroup t.dep j k D m ∧ P m=D
  case neg =>
    push Not at full
    obtain ⟨m,gm,op⟩ := t.no_whole pr gi full
    exact Or.inl (Or.inr ⟨m,gm,op.imp_left Or.inl⟩)
  obtain ⟨m,gm,pm⟩ := full
  have big := lt_of_not_ge sm
  have even := colourLaw m
  rw [pm] at even
  obtain ⟨x,hx⟩ := (t.partition.sat m).nr
  let l := fun x => digitsOf π x j.rev.val
  let r := fun x => digitsOf ρ x k.rev.val
  by_cases one : ∀ y ∈ P m, l y=l x
  · exact Or.inl (Or.inr ⟨m,gm,Or.inl (Or.inl (Or.inl ⟨_,one⟩))⟩)
  by_cases two : ∀ y ∈ P m, r y=r x
  · exact Or.inl (Or.inr ⟨m,gm,Or.inl (Or.inl (Or.inr (Or.inl ⟨_,two⟩)))⟩)
  push Not at one two
  obtain ⟨y,hy,ly⟩ := one
  obtain ⟨w,hw,rw⟩ := two
  obtain ⟨a,ha,b,hb,la,rb⟩ := cross_pair l r y x w x hy hx hw hx ly rw
  rw [pm] at ha hb
  obtain ⟨row,col,h⟩ := t.shape_at red (even big) ha hb la rb (t.key m)
  exact Or.inr ⟨m,⟨⟨red,big,gm,pm,even big,a,b,ha,hb,la,rb,row,col,h⟩⟩⟩

theorem Interior.reached_frontier (pr : Primes p q) (gi : sameGroup t.dep j k D i)
    (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    {n : Multiset (Box N a b)}
    (g : Program M A B e α β (source A B a b) n)
    (row : ∀ m, ∃ b ∈ n, b.rows=P m) :
    Candidate t ∨ ∃ m, Nonempty (ManyColours t m) := by
  have law := reached_colours t.sp t.eq t.odd t.two
    (Nat.coprime_two_left.mp pr.cp) (Nat.coprime_two_left.mp pr.cq) g
  apply t.frontier pr gi
  intro m
  obtain ⟨b,mem,eq⟩ := row m
  rw [← eq];exact law b mem

end OrderFour.Advance
