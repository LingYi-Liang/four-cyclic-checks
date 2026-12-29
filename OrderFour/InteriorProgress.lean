import OrderFour.LayoutSize
import OrderFour.RebasedColumns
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


open Ternary

omit [Fintype ι] in
theorem HiddenRun.impossible (pr : Primes p q) (u : HiddenRun t i) : False := by
  have h := u.distinct.1
  subst p
  obtain ⟨m⟩ := u.distribution
  obtain ⟨c⟩ := Pattern.centre (t:=t) m
  obtain ⟨o⟩ := build_base u
  let lay := normalizedLayout c o pr
  exact lay.impossible m.pm m.pl c.six (by rw [relocate_card];exact t.two)
    (by rw [relocate_card];exact u.data.even)

/-- Local progress at two unread axes, including the prime three.
No hypotheses on the colour pattern, visibility, or residue trees. -/
theorem Interior.progress (pr : Primes p q) (gi : sameGroup t.dep j k D i)
    (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    {n : Multiset (Box N a b)}
    (path : Program M A B e α β (source A B a b) n)
    (rows : ∀ m, ∃ b ∈ n, b.rows=P m) : Candidate t := by
  rcases t.local_reduction pr gi α β path rows with done|⟨m,⟨u⟩⟩
  · exact done
  exact (u.impossible pr).elim

end OrderFour.Advance
