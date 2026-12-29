import OrderFour.SecondDirection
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

variable {L H : ZMod (index p q j k)} {l n o : ι} {g : ManyColours t i}
variable {p' q' : ℕ} {α : ZMod N → Fin p'} {β : ZMod N → Fin q'}
variable {x' z' : ZMod N}
variable (c : EmptyComparison g l n L H)

include c

theorem EmptyComparison.two_tests (one : Perpendicular t l L β)
    (two : Perpendicular t n H β) (d : Detected t (f l) (f n) x z)
    (cross : ∀ r : ZMod N → Bool, (∀ b, Balanced (side D r b) β) →
      (∀ b, (side D r b).Nonempty) → ∃ u v, Detected t (f l) (f n) u v ∧ r u≠r v) :
    Twin t l n := by
  rcases c.obtain_wave d with ⟨m,a⟩|⟨m,a⟩
  · exact a.second d one cross
  apply Twin.turn
  apply a.second ⟨d.1,d.2.1,d.2.2.symm⟩ two
  intro r b n
  obtain ⟨u,v,h,k⟩ := cross r b n
  exact ⟨u,v,⟨h.1,h.2.1,h.2.2.symm⟩,k⟩

theorem EmptyComparison.twin_p (pr : Primes p q)
    (one : Perpendicular t l L (primary ρ k)) (two : Perpendicular t n H (primary ρ k))
    (bal : Balanced D (primary π j))
    (counts : EqualCounts D (primary π j) (score e M (f l) (f n)))
    (diff : colour t.eq (f l)≠colour t.eq (f n)) (vis : Visible t (f l) (f n)) : Twin t l n := by
  obtain ⟨x,z,d⟩ := observed vis
  obtain ⟨cl,nz⟩ := polarity_sides t.eq t.odd g.many bal counts diff
  have cross (r : ZMod N → Bool) (b : ∀ s, Balanced (side D r s) (primary ρ k))
      (pos : ∀ s, (side D r s).Nonempty) :
      ∃ u v, Detected t (f l) (f n) u v ∧ r u≠r v := by
    obtain ⟨u,hu,v,hv,d1,d2,e1,e2⟩ := crossed_classes pr.odd (Primes_bounds pr).2.1 cl b nz pos
    exact ⟨u,v,visible_polarity ⟨hu,hv,e1,e2⟩ d1,d2⟩
  exact c.two_tests one two d cross

theorem EmptyComparison.twin_q (pr : Primes p q)
    (one : Perpendicular t l L (primary π j)) (two : Perpendicular t n H (primary π j))
    (bal : Balanced D (primary ρ k))
    (counts : EqualCounts D (primary ρ k) (score e M (f l) (f n)))
    (diff : colour t.eq (f l)≠colour t.eq (f n)) (vis : Visible t (f l) (f n)) : Twin t l n := by
  obtain ⟨x,z,d⟩ := observed vis
  obtain ⟨cl,nz⟩ := polarity_sides t.eq t.odd g.many bal counts diff
  have cross (r : ZMod N → Bool) (b : ∀ s, Balanced (side D r s) (primary π j))
      (pos : ∀ s, (side D r s).Nonempty) :
      ∃ u v, Detected t (f l) (f n) u v ∧ r u≠r v := by
    obtain ⟨u,hu,v,hv,d2,d1,e1,e2⟩ := crossed_classes pr.odd (Primes_bounds pr).2.1 b cl pos nz
    exact ⟨u,v,visible_polarity ⟨hu,hv,e1,e2⟩ d1,d2⟩
  exact c.two_tests one two d cross

end OrderFour.Advance
