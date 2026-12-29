import OrderFour.StopsFromPaths
import OrderFour.Assembly
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {a : Trace p} {b : Trace q}
variable {Y : Type*} {p0 : Primes p q}

omit [NeZero p] [NeZero q] in
theorem Primes_bounds (h : Primes p q) : 3 ≤ p ∧ 4 < q ∧ Odd p ∧ Odd q := by
  have pl := Nat.coprime_two_left.mp h.cp
  have qr := Nat.coprime_two_left.mp h.cq
  have := Nat.odd_iff.mp qr
  have := h.lt
  have := h.odd
  exact ⟨by omega,by omega,pl,qr⟩

theorem from_openings [DecidableEq X] {L R : Y → X → Finset ℕ}
    {pol : X → Y → Bool} {f : X → Bool}
    {α : X → Atoms.Stream p} {β : X → Atoms.Stream q} (h : Primes p q)
    (rows : ∀ y, Opening ⟨α,L y⟩ ⟨β,R y⟩ u v (fun x => pol x y) f) :
    ∃ cuts, ∃ r : Atoms.Model p q u v cuts, r.present pol f := by
  obtain ⟨hp,hq,op,oq⟩ := Primes_bounds h
  exact build_stops hp hq h.pq op oq α β L R pol f rows

theorem openings_agree [DecidableEq X] [DecidableEq Y] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    {L R : Y → X → Finset ℕ} {L' R' : X → Y → Finset ℕ}
    {pol : X → Y → Bool} {f : X → Bool} {f' : Y → Bool}
    {α : X → Atoms.Stream p} {β : X → Atoms.Stream q}
    {γ : Y → Atoms.Stream p} {δ : Y → Atoms.Stream q} (h : Primes p q)
    (rows : ∀ y, Opening ⟨α,L y⟩ ⟨β,R y⟩ u v (fun x => pol x y) f)
    (cols : ∀ x, Opening ⟨γ,L' x⟩ ⟨δ,R' x⟩ u v (fun y => !(pol x y)) f') :
    ∃ t, ∀ x y, pol x y = t := by
  obtain ⟨_,r,hr⟩ := from_openings (pol:=pol) h rows
  obtain ⟨_,m,hm⟩ := from_openings (pol:=fun y x => !(pol x y)) h cols
  exact (Atoms.oneType r m hr hm).elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)

end OrderFour.Selections
