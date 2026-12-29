import OrderFour.FinishSwitch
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

def Closed (P : ι → Finset (Cyclic p q a b)) (I : Finset ι) :=
  ∀ i ∈ I, ∀ x ∈ P i, ∀ j, x ∈ P j → j ∈ I

omit [NeZero p] [NeZero q] in
theorem Closed.rest {I J : Finset ι} [DecidableEq ι] (hi : Closed P I)
    (hj : Closed P J) : Closed P (I \ J) := by
  intro i h x hx j hz
  obtain ⟨m,n⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨hi i m x hx j hz,fun v => n (hj j v x hz i hx)⟩

theorem LastStage.remove (w : LastStage h A B e P Q) {I : Finset ι}
    (hi : i ∈ I) (cl : Closed P I) :
    ∃ J ⊆ I, J.Nonempty ∧ Closed P J ∧ Closes h A B e P Q H G u v J := by
  by_cases s : (P i).card=1
  · refine ⟨{i},singleton_subset_iff.mpr hi,singleton_nonempty _,?_,w.one s⟩
    intro k hk x hx j hz
    rw [mem_singleton.mp hk] at hx
    exact mem_singleton.mpr (w.unique s hx hz)
  have cap := w.cap i
  have pos := card_pos.mpr (w.part.sat i).nr
  have two : (P i).card=2 := by omega
  obtain ⟨j,ne,eq,un,dj⟩ := w.mate two
  obtain ⟨x,hx⟩ := (w.part.sat i).nr
  have hj := cl i hi x hx j (eq ▸ hx)
  refine ⟨{i,j},insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩,insert_nonempty _ _,?_,w.pair ne two eq un dj⟩
  intro k hk z hz l hl
  have mem : z ∈ P i := by
    rcases mem_insert.mp hk with rfl|h
    · exact hz
    · rw [eq,← mem_singleton.mp h];exact hz
  simpa only [mem_insert,mem_singleton] using w.no_third eq un mem hl

theorem LastStage.close (w : LastStage h A B e P Q) {I : Finset ι} (cl : Closed P I) :
    Closes h A B e P Q H G u v I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp only [Closes,empty_val,biUnion_empty,Multiset.map_zero];exact .id _
    obtain ⟨J,sub,ne,cj,done⟩ := w.remove (H:=H) (G:=G) (u:=u) (v:=v) hi cl
    have still := ih (I \ J) (sdiff_ssubset sub ne) (cl.rest cj)
    have dis : Disjoint J (I \ J) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    have rows : Disjoint (J.biUnion P) ((I \ J).biUnion P) := by
      apply disjoint_left.mpr
      intro x hx hz
      obtain ⟨j,m,t⟩ := mem_biUnion.mp hx
      obtain ⟨k,n,s⟩ := mem_biUnion.mp hz
      exact (mem_sdiff.mp n).2 (cj j m x t k s)
    have out := done.union still dis rows
    rwa [union_sdiff_of_subset sub] at out

theorem LastStage.finish [Fintype ι] (w : LastStage h A B e P Q) :
    Program (p^a*q^b) A B e (lettersP h) (lettersQ h)
      (batch (pack P Q H G u v)) (sink A B H G u v) := by
  have cover : univ.biUnion P=A := by
    ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨i,_,hx⟩
      exact (w.part.sat i).rows hx
    intro hx
    obtain ⟨y,hy⟩ := w.sp.symm.1
    obtain ⟨i,⟨mem,_⟩,_⟩ := w.part.cover x hx y hy
    exact ⟨i,mem_univ _,mem⟩
  have all := w.close (H:=H) (G:=G) (u:=u) (v:=v)
    (show Closed P univ from fun _ _ _ _ _ _ => mem_univ _)
  rw [Closes,cover,← as_batch A] at all
  exact all

end OrderFour.Terminal
