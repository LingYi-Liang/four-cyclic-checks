import OrderFour.Terminal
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

structure LastStage (h : Primes p q) (A B : Finset (Cyclic p q a b)) (e : Bool)
    (P Q : ι → Finset (Cyclic p q a b)) : Prop where
  sp : Spectral A B
  two : B.card%4=2
  part : Partition A B (twisted (shearPhase e)) P Q
  same : ∀ i, Together (P i)

variable (w : LastStage h A B e P Q)
include w

theorem LastStage.cap (i : ι) : (P i).card ≤ 2 :=
  (w.same i).cap h w.sp w.two (w.part.sat i).rows

theorem LastStage.whole (one : (P i).card=1) : Q i=B := by
  have s := (w.part.sat i).size
  rw [one,one_mul] at s
  exact eq_of_subset_of_card_le (w.part.sat i).cols s.ge

theorem LastStage.matching (ne : i≠j) (hx : x ∈ P i) (hz : x ∈ P j) :
    (P i).card=2 ∧ P i=P j ∧ B=Q i ∪ Q j ∧ Disjoint (Q i) (Q j) := by
  have dj := w.part.disjoint_on_row hx hz ne
  have count {s t : ι} (dis : Disjoint (Q s) (Q t)) : (P s).card=2 := by
    have pos := card_pos.mpr (w.part.sat s).nr
    have cap := w.cap s
    have miss : (P s).card≠1 := by
      intro one
      obtain ⟨u,hu⟩ := (w.part.sat t).nt
      have mem := (w.part.sat t).cols hu
      rw [← w.whole one] at mem
      exact disjoint_left.mp dis mem hu
    omega
  have si := count dj
  have sj := count dj.symm
  have bound := ((w.same i).join (w.same j) hx hz).cap h w.sp w.two
    (union_subset (w.part.sat i).rows (w.part.sat j).rows)
  have eq1 : P i=P i ∪ P j := eq_of_subset_of_card_le subset_union_left (by omega)
  have eq2 : P j=P i ∪ P j := eq_of_subset_of_card_le subset_union_right (by omega)
  refine ⟨si,eq1.trans eq2.symm,?_,dj⟩
  symm
  apply eq_of_subset_of_card_le (union_subset (w.part.sat i).cols (w.part.sat j).cols)
  rw [card_union_of_disjoint dj]
  have s := (w.part.sat i).size
  have t := (w.part.sat j).size
  rw [si] at s
  rw [sj] at t
  omega

theorem LastStage.mate (size : (P i).card=2) :
    ∃ j, i≠j ∧ P i=P j ∧ B=Q i ∪ Q j ∧ Disjoint (Q i) (Q j) := by
  have small := (w.part.sat i).size
  rw [size] at small
  have pos := card_pos.mpr (w.part.sat i).nt
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card (show (Q i).card<B.card by omega)
  obtain ⟨x,hx⟩ := (w.part.sat i).nr
  obtain ⟨j,⟨jx,jy⟩,_⟩ := w.part.cover _ ((w.part.sat i).rows hx) _ hy
  have ne : i≠j := by rintro rfl;exact ny jy
  exact ⟨j,ne,(w.matching ne hx jx).2⟩

theorem LastStage.unique (one : (P i).card=1) (hx : x ∈ P i) (hz : x ∈ P j) : j=i := by
  by_contra ne
  have := (w.matching (Ne.symm ne) hx hz).1
  omega

theorem LastStage.no_third (same : P i=P j) (union : B=Q i ∪ Q j) {k : ι}
    (hx : x ∈ P i) (hz : x ∈ P k) : k=i ∨ k=j := by
  obtain ⟨y,hy⟩ := (w.part.sat k).nt
  have mem := (w.part.sat k).cols hy
  rw [union,mem_union] at mem
  have un := w.part.cover _ ((w.part.sat k).rows hz) _ ((w.part.sat k).cols hy)
  exact mem.imp (fun l => un.unique ⟨hz,hy⟩ ⟨hx,l⟩)
    (fun l => un.unique ⟨hz,hy⟩ ⟨same ▸ hx,l⟩)

end OrderFour.Terminal
