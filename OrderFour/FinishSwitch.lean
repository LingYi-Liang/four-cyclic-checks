import OrderFour.EndBatches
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

omit [NeZero p] [NeZero q] in
theorem halves (un : D=R ∪ T) (dj : Disjoint R T) :
    ∃ f, half D f false=R ∧ half D f true=T := by
  refine ⟨fun x => decide (x ∉ R),?_,?_⟩
  · ext x
    simp [half,un]
  · ext x
    simp only [half,mem_filter,un,mem_union,decide_eq_true_eq]
    exact ⟨fun a => a.1.resolve_left a.2,
      fun ht => ⟨Or.inr ht,fun l => disjoint_left.mp dj l ht⟩⟩

theorem single_row (hx : x ∈ A) (ne : B.Nonempty) :
    Saturated A B (twisted (shearPhase e)) {x} B := by
  refine ⟨singleton_subset_iff.mpr hx,Subset.rfl,singleton_nonempty _,ne,?_,by simp⟩
  intro y hy z hz w _ t _
  rw [mem_singleton.mp hy,mem_singleton.mp hz,mul_comm]

theorem LastStage.pair (w : LastStage h A B e P Q)
    (ne : i≠j) (sz : (P i).card=2)
    (eq : P i=P j) (un : B=Q i ∪ Q j) (dj : Disjoint (Q i) (Q j)) :
    Closes h A B e P Q H G u v {i,j} := by
  obtain ⟨x,z,diff,xz⟩ := card_eq_two.mp sz
  have hx : x ∈ P i := by rw [xz];simp
  have hz : z ∈ P i := by rw [xz];simp
  obtain ⟨r,rx,rz⟩ := halves (show P i={x} ∪ {z} by rw [xz];simp)
    (show Disjoint {x} {z} by simpa using diff)
  obtain ⟨t,ti,tj⟩ := halves un dj
  have gate : Switch (p^a*q^b) A B e (P i) B r t := by
    refine ⟨fun u hu v hv _ _ _ _ => dvd_mul_of_dvd_left (w.same i u hu v hv) _,?_,?_⟩
    · intro k
      cases k
      · rw [rx];exact single_row ((w.part.sat i).rows hx) w.sp.symm.1
      · rw [rz];exact single_row ((w.part.sat i).rows hz) w.sp.symm.1
    · intro k
      cases k
      · rw [ti];exact w.part.sat i
      · rw [tj,eq];exact w.part.sat j
  have fp : Frozen (lettersP h) (P i) B H := by
    intro u hu v hv _ _ _ _
    rw [((w.same i).fixed h hu hv).1];exact ⟨rfl,rfl⟩
  have fq : Frozen (lettersQ h) (P i) B G := by
    intro u hu v hv _ _ _ _
    rw [((w.same i).fixed h hu hv).2];exact ⟨rfl,rfl⟩
  have g := Program.binary (u:=u) (v:=v) gate fp fq
  rw [onCols,ti,tj,onRows,rx,rz] at g
  have tail (s : Cyclic p q a b) (hs : s ∈ P i) :
      Program (p^a*q^b) A B e (lettersP h) (lettersQ h)
        {box (P i) {s} B H G u v} {entry B H G u v s} :=
    .skip (singleton_subset_iff.mpr hs) Subset.rfl
  have fin := sum_program (tail x hx) (tail z hz)
  rw [Multiset.singleton_add,Multiset.singleton_add] at fin
  have bi : ({i,j} : Finset ι).biUnion P={x,z} := by
    rw [biUnion_insert,singleton_biUnion,← eq,union_idempotent,xz]
  rw [Closes,bi,insert_val_of_notMem (notMem_singleton.mpr ne),singleton_val,
    insert_val_of_notMem (notMem_singleton.mpr diff),singleton_val,Multiset.map_cons,
    Multiset.map_cons,Multiset.map_singleton,Multiset.map_singleton,pack,pack,← eq]
  exact g.trans fin

end OrderFour.Terminal
