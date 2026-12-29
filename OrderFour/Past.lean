import OrderFour.Maximal
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool} {J : ZMod N → ZMod N → Prop}

variable {p q a b u v : ℕ} [NeZero p] [NeZero q]
variable {α : ZMod N → Atoms.Stream p} {β : ZMod N → Atoms.Stream q}
variable {L L' : ZMod N → Finset (Fin a)} {S S' : ZMod N → Finset (Fin b)}

def disjointTests (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    (L : ZMod N → Finset (Fin a)) (S : ZMod N → Finset (Fin b)) (y w : ZMod N) :=
  (Selections.finite α L).clash 0 y w ∨ (Selections.finite β S).clash 0 y w

structure Past (F : ZMod N → ZMod N → ℂ) (D R T : Finset (ZMod N))
    (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    (L : ZMod N → Finset (Fin a)) (S : ZMod N → Finset (Fin b)) (u v : ℕ) : Prop where
  boundL : ∀ y ∈ T, (L y).card=u
  boundR : ∀ y ∈ T, (S y).card=v
  sep : Maximal F D R T (disjointTests α β L S)

omit [NeZero N] [NeZero p] [NeZero q] in
theorem Past.valid {U : Finset (ZMod N)}
    (h : Past F D R T α β L S u v) (le : U ⊆ T) (size : U.card=p^u*q^v)
    (sep : Apart U (disjointTests α β L S)) :
    Valid (Selections.finite α L) (Selections.finite β S) U 0 0 u v :=
  ⟨fun x hx => (finite_count _ _ x).trans (h.boundL _ (le hx)),
    fun x hx => (finite_count _ _ x).trans (h.boundR _ (le hx)),size,sep⟩

omit [NeZero p] [NeZero q] in
theorem Past.on_half (gate : Switch M A B e D W r t) (i j : Bool)
    (past : Past (twisted (shearPhase e)) D (half D r i) W α β L S u v)
    (card : W.card=2*p^u*q^v) (eq : N=4*M) (sp : Spectral A B) :
    Valid (Selections.finite α L) (Selections.finite β S) (half W t j) 0 0 u v := by
  have hw := (gate.reverse sp eq).equal_card j
  rw [card,Nat.mul_assoc] at hw
  exact past.valid (filter_subset _ _) (Nat.mul_left_cancel (by decide : 0<2) hw).symm
    (at_restoration gate i j past.sep)

/-- Complete past positions agree even on the columns that cancel
from one of the outputs. -/
theorem restoration_history (h : Primes p q) (gate : Switch M A B e D W r t)
    (sp : Spectral A B) (eq : N=4*M) (size : W.card=2*p^u*q^v)
    (m : Past (twisted (shearPhase e)) D (half D r false) W α β L S u v)
    (n : Past (twisted (shearPhase e)) D (half D r true) W α β L' S' u v)
    (y : ZMod N) (hy : y ∈ W) : L y=L' y ∧ S y=S' y := by
  let z : ↥(half W t (t y)) := ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  have old := Past.on_half gate false (t y) m size eq sp
  have new := Past.on_half gate true (t y) n size eq sp
  exact (Selections.compare h.left.two_le (Primes_bounds h).2.1 h.pq
    (on_subset old) (on_subset new) z).same

omit [NeZero p] [NeZero q] in
theorem restore_invariant (gate : Switch M A B e D W r t)
    (past : Past (twisted (shearPhase e)) D (half D r false) W α β L S u v)
    (j : Bool) : Past (twisted (shearPhase e)) D D (half W t j) α β L S u v := by
  have sub : half W t j ⊆ W := filter_subset _ _
  refine ⟨fun _ h => past.boundL _ (sub h),fun _ h => past.boundR _ (sub h),?_⟩
  intro y hy z hz ne bad
  exact (bad (at_restoration gate false j past.sep y hy z hz ne)).elim

omit [NeZero p] [NeZero q] in
theorem split_invariant (gate : Switch M A B e D W r t) (sp : Spectral A B)
    (eq : N=4*M) (two : B.card%4=2)
    (past : ∀ j, Past (twisted (shearPhase e)) D D (half W t j) α β L S u v) (i : Bool) :
    Past (twisted (shearPhase e)) D (half D r i) W α β L S u v :=
  ⟨fun y hy => (past (t y)).boundL y (mem_filter.mpr ⟨hy,rfl⟩),
   fun y hy => (past (t y)).boundR y (mem_filter.mpr ⟨hy,rfl⟩),
   split gate sp eq two (fun j => (past j).sep) i⟩

end OrderFour.History
