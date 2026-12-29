import OrderFour.ThreeFork
import OrderFour.WholeCases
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


/-- The only remaining local alternative in the two-axis case.
All row pairs separated in both digits have the same residue modulo
four within each pair. The actual whole waves are retained. -/
structure HiddenRun (t : Interior M A B D e P Q f π ρ j k) (i : ι) where
  data : ManyColours t i
  r : Fin p → ι
  run : ColumnRun t i 0 r
  distinct : ThreeDistinct t r
  hidden : ∀ x z, Joint t x z → colour t.eq x=colour t.eq z

theorem Interior.local_reduction (pr : Primes p q) (gi : sameGroup t.dep j k D i)
    (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    {n : Multiset (Box N a b)}
    (path : Program M A B e α β (source A B a b) n)
    (rows : ∀ m, ∃ b ∈ n, b.rows=P m) :
    Candidate t ∨ ∃ m, Nonempty (HiddenRun t m) := by
  rcases t.reached_cases pr gi α β path rows with done|⟨m,data,h⟩
  · exact Or.inl done
  cases h with
  | opposite a b l r =>
    have diag : DoublePattern data := ⟨⟨a,0,l⟩,⟨b,0,r⟩⟩
    exact Or.inl (diag.progress pr)
  | left r run bal v w diff seen => exact Or.inl (data.repeated_p pr run bal diff seen)
  | right r run bal v w diff seen => exact Or.inl (data.repeated_q pr run bal diff seen)
  | three r run distinct =>
    by_cases h : ∀ x z, Joint t x z → colour t.eq x=colour t.eq z
    · exact Or.inr ⟨m,⟨⟨data,r,run,distinct,h⟩⟩⟩
    push Not at h
    obtain ⟨x,z,d,ne⟩ := h
    exact Or.inl (data.three_seen pr run distinct d ne)

theorem Interior.local_above_three (pr : Primes p q) (large : 3<p)
    (gi : sameGroup t.dep j k D i)
    (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    {n : Multiset (Box N a b)}
    (path : Program M A B e α β (source A B a b) n)
    (rows : ∀ m, ∃ b ∈ n, b.rows=P m) : Candidate t := by
  rcases t.local_reduction pr gi α β path rows with done|⟨m,⟨u⟩⟩
  · exact done
  exact (large.ne u.distinct.1.symm).elim

end OrderFour.Advance
