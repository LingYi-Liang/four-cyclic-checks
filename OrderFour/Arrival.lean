import OrderFour.Width
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Tiling.Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

open Histories Atoms Tiling
variable {D W : Finset (Cyclic p q a b)}
variable {c t : Cyclic p q a b → Bool}
variable {H H' : Cyclic p q a b → Cyclic p q a b → Finset (Fin a)}
variable {G G' : Cyclic p q a b → Cyclic p q a b → Finset (Fin b)}
variable {τ : Perms p} {σ : Perms q}

theorem Sweep.total (g : Sweep h e u v l r) (sp : Spectral A B) (two : B.card%4=2) :
    A.card=2*(p^u*q^v) := by
  have w := (Program.width h.left.pos h.right.pos (Nat.mul_assoc _ _ _) sp two g)
    (source_width _ _)
  obtain ⟨x,hx⟩ := sp.1
  have ends : B.card=p^u*q^v ∨ B.card=2*(p^u*q^v) :=
    w _ (Multiset.mem_map.mpr ⟨(⟨x,hx⟩ : ↥A),mem_univ _,rfl⟩)
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right u).mul_right (h.cq.pow_right v))
  rw [Nat.odd_iff] at odd
  rw [sp.2.1]
  omega

theorem Sweep.blocks (g : Sweep h e u v l r) (sp : Spectral A B) (two : B.card%4=2)
    (τ : Perms p) (σ : Perms q) :
    Sparse A B (twisted (shearPhase e)) (Live h A B l r τ σ) := by
  have sz := g.total sp two
  have pk := card_pos.mpr sp.1
  exact (g.apply sp two τ σ).sparse (Pairing.signed sp (Nat.mul_assoc _ _ _) e)
    (by omega) sz (Live.sub h τ σ)

/-- A prefix of the actual unfiltered schedule, ending at the
column halves of a binary change. The untouched boxes are arbitrary. -/
def Arrives (h : Primes p q) (A B : Finset (Cyclic p q a b)) (e : Bool)
    (D W : Finset (Cyclic p q a b)) (t : Cyclic p q a b → Bool)
    (H : Cyclic p q a b → Cyclic p q a b → Finset (Fin a))
    (G : Cyclic p q a b → Cyclic p q a b → Finset (Fin b)) :=
  ∃ u v m, Program (p^a*q^b) A B e (lettersP h) (lettersQ h)
    (source A B a b) (onCols D W t H G u v + m)

theorem Arrives.data (g : Arrives h A B e D W t H G)
    (gate : Switch (p^a*q^b) A B e D W c t) (sp : Spectral A B) (two : B.card%4=2) :
    Common D W H G ∧ ∀ i, ∀ x ∈ D, Exact (Selections.finite (lettersP h) (H x))
      (Selections.finite (lettersQ h) (G x)) (half W t i) 0 0 := by
  obtain ⟨u,v,m,prog⟩ := g
  have w := prog.width h.left.pos h.right.pos (Nat.mul_assoc _ _ _) sp two (source_width _ _)
  have ht := (prog.filter h (Nat.mul_assoc _ _ _) sp two (source_tracked _ _ _)).1
  have wc : Width p q (onCols D W t H G u v) :=
    fun _ hz => w _ (Multiset.mem_add.mpr (Or.inl hz))
  have tr : Tracked (twisted (shearPhase e)) (lettersP h) (lettersQ h)
      (onCols D W t H G u v) :=
    fun _ hz => ht _ (Multiset.mem_add.mpr (Or.inl hz))
  have old (i) : Track (twisted (shearPhase e)) D D (half W t i)
      (lettersP h) (lettersQ h) H G u v := by
    cases i
    · exact (Tracked.two.mp tr).1
    · exact (Tracked.two.mp tr).2
  refine ⟨fun x hx z hz y hy => (old (t y)).same x hx z hz y (mem_filter.mpr ⟨hy,rfl⟩),?_⟩
  intro i x hx
  have past := (old i).each _ hx
  exact (past.valid (Subset.refl _) (width_one gate two wc i)
    (past.sep.full (odd_half gate two i))).exact

end OrderFour.History
