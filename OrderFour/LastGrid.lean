import OrderFour.Close
set_option autoImplicit false
noncomputable section
namespace OrderFour.Terminal
open History Changes Rect Finset Selections Filtering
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

variable {R S T : Finset (Cyclic p q a b)}
variable {x y z : Cyclic p q a b}

variable {ι : Type} {P Q : ι → Finset (Cyclic p q a b)} {i j : ι}

variable {m n : ι → ℕ} {D₀ : ι → Finset (Cyclic p q a b)}
variable {H₀ : ι → Cyclic p q a b → Cyclic p q a b → Finset (Fin a)}
variable {G₀ : ι → Cyclic p q a b → Cyclic p q a b → Finset (Fin b)}

def raw (D P Q : ι → Finset (Cyclic p q a b))
    (H : ι → Cyclic p q a b → Cyclic p q a b → Finset (Fin a))
    (G : ι → Cyclic p q a b → Cyclic p q a b → Finset (Fin b))
    (m n : ι → ℕ) (i : ι) :=
  box (D i) (P i) (Q i) (H i) (G i) (m i) (n i)

theorem LastStage.total (w : LastStage h A B e P Q)
    (width : (Q i).card=p^u*q^v ∨ (Q i).card=2*(p^u*q^v)) :
    B.card=2*p^u*q^v := by
  have size := (w.part.sat i).size
  have count := w.cap i
  have pos := card_pos.mpr (w.part.sat i).nr
  have two := w.two
  have odd := Nat.coprime_two_left.mp ((h.cp.pow_right u).mul_right (h.cq.pow_right v))
  rw [Nat.odd_iff] at odd
  rw [Nat.mul_assoc]
  rcases show (P i).card=1 ∨ (P i).card=2 from by omega with k|k
  · rw [k,one_mul] at size
    omega
  · rw [k] at size
    omega

theorem replace_all {I : Finset ι} {U V : ι → Box (4*p^a*q^b) a b}
    (single : ∀ i, Program (p^a*q^b) A B e (lettersP h) (lettersQ h) {U i} {V i}) :
    Program (p^a*q^b) A B e (lettersP h) (lettersQ h) (I.val.map U) (I.val.map V) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [empty_val,Multiset.map_zero,Multiset.map_zero];exact .id _
  | insert i I hi ih =>
    rw [insert_val_of_notMem hi,Multiset.map_cons,Multiset.map_cons,
      ← Multiset.singleton_add,← Multiset.singleton_add]
    exact sum_program (single i) ih

/-- At the last stage the labels can be local to each box. A
single global count on each axis is a conclusion of the proof. -/
theorem LastStage.complete [Fintype ι] (w : LastStage h A B e P Q)
    (sub : ∀ i, P i ⊆ D₀ i)
    (marks : ∀ i, ∀ x ∈ P i, ∀ y ∈ Q i, H₀ i x y=H x y ∧ G₀ i x y=G x y)
    (arrive : Program (p^a*q^b) A B e (lettersP h) (lettersQ h)
      (source A B a b) (batch (raw D₀ P Q H₀ G₀ m n))) :
    ∃ u v, B.card=2*p^u*q^v ∧
      Program (p^a*q^b) A B e (lettersP h) (lettersQ h)
        (source A B a b) (sink A B H G u v) := by
  have width := arrive.width h.left.pos h.right.pos (Nat.mul_assoc _ _ _)
    w.sp w.two (source_width _ _)
  have total (i) : B.card=2*p^(m i)*q^(n i) := by
    apply w.total (i:=i)
    exact width _ (Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  obtain ⟨x,hx⟩ := w.sp.1
  obtain ⟨y,hy⟩ := w.sp.symm.1
  obtain ⟨j,_,_⟩ := w.part.cover _ hx _ hy
  refine ⟨m j,n j,total j,arrive.trans (Program.trans ?_ w.finish)⟩
  apply replace_all
  intro i
  obtain ⟨eq1,eq2⟩ := same_counts h ((total i).symm.trans (total j))
  rw [raw,pack,eq1,eq2]
  exact (Program.skip (sub i) Subset.rfl).trans (.relabel (marks i))

end OrderFour.Terminal
