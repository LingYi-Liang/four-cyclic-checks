import OrderFour.Sheets

/- The simultaneous-skip argument of Lemma 7.1. The opposite initial
paths reach far enough to decide the reflected position. The decisions
agree by the crossing induction, so selection by one output would be
a collision of the two odd targets. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling Filtering
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {A B : Finset (Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}
variable (s : Sheet h u v A B f l r)

theorem Sheet.flagL (sp : Spectral A B) (i : ↥A) (x z : ↥B) (k : Fin a)
    (sx : k.val < s.nl i x) (sz : k.val < s.nl i z)
    (sel : k ∈ l i x) : k ∈ l i z := by
  let α := fun a' : ↥A => seq (h.coords a b a'.val).1.2
  let β := fun a' : ↥A => seq (h.coords a b a'.val).2
  have rd := readings α β u v 2 h.left.two_le (Primes_bounds h).2.1
    (by decide) le_rfl h.pq
  have result := common_flag rd i (P:=PlanL h A (fun i => l i x))
    (P':=PlanL h A (fun i => l i z)) (Q:=PlanR h A (fun i => r i x))
    (Q':=PlanR h A (fun i => r i z)) rfl rfl rfl rfl (s.path sp i x)
    (s.path sp i z) k sx sz (mem_image_of_mem Fin.val sel)
  obtain ⟨j,hj,hk⟩ := mem_image.mp result
  exact Fin.ext hk ▸ hj

theorem Sheet.flagR (sp : Spectral A B) (i : ↥A) (x z : ↥B) (k : Fin b)
    (sx : k.val < s.nr i x) (sz : k.val < s.nr i z)
    (sel : k ∈ r i x) : k ∈ r i z := by
  let α := fun a' : ↥A => seq (h.coords a b a'.val).1.2
  let β := fun a' : ↥A => seq (h.coords a b a'.val).2
  have rd := readings α β u v 2 h.left.two_le (Primes_bounds h).2.1
    (by decide) le_rfl h.pq
  have result := common_flag_right rd i (P:=PlanR h A (fun i => r i x))
    (P':=PlanR h A (fun i => r i z)) (Q:=PlanL h A (fun i => l i x))
    (Q':=PlanL h A (fun i => l i z)) rfl rfl rfl rfl (s.path sp i x)
    (s.path sp i z) k sx sz (mem_image_of_mem Fin.val sel)
  obtain ⟨j,hj,hk⟩ := mem_image.mp result
  exact Fin.ext hk ▸ hj

def Depth {X : Type*} {p : ℕ} (P : Plan X p) (x z : X) (d m n : ℕ) :=
  ∀ i : Fin d, prefixOf (P.seq x) i.val=prefixOf (P.seq z) i.val →
    P.seq x i.val ≠ P.seq z i.val → i.rev.val < m ∧ i.rev.val < n

def Overlap (_s : Sheet h u v A B f l r) {f' l' r'} (t : Sheet h u v B A f' l' r') :=
  ∀ j x z, x ≠ z → PassTogether (PlanL h A (fun i => l i j)) (PlanR h A (fun i => r i j))
    x z → Depth (PlanL h A (fun i => l i j)) x z a (t.nl j x) (t.nl j z) ∧
    Depth (PlanR h A (fun i => r i j)) x z b (t.nr j x) (t.nr j z)

omit [NeZero p] in
theorem skip_back {X : Type*} {α : X → Atoms.Stream p} {L : X → Finset (Fin a)}
    {x z : X} {m n : ℕ} (depth : Depth (finite α L) x z a m n)
    (pass : ¬(finite α L).clash 0 x z)
    (same : ∀ i : Fin a, i.val < m → i.val < n →
        i ∈ OrderFour.Pure.flip (L x) →
        i ∈ OrderFour.Pure.flip (L z)) :
    Refuses (finite α L) 0 x z := by
  intro j _ eq ne marked
  obtain ⟨i,hi,rfl⟩ := mem_image.mp marked
  obtain ⟨lt,lt'⟩ := depth i eq ne
  have sel : i.rev ∈ OrderFour.Pure.flip (L x) :=
    OrderFour.Pure.mem_flip.mpr (by simpa)
  have chosen : i.rev ∈ OrderFour.Pure.flip (L z) := same i.rev lt lt' sel
  have hz : i ∈ L z := by simpa using OrderFour.Pure.mem_flip.mp chosen
  exact pass ⟨i.val, mem_filter.mpr ⟨mem_image_of_mem Fin.val hi,Nat.zero_le _⟩,
    mem_filter.mpr ⟨mem_image_of_mem Fin.val hz,Nat.zero_le _⟩,eq,ne⟩

theorem Sheet.open_all (sp : Spectral A B) {f'}
    (t : Sheet h u v B A f' (fun j x => OrderFour.Pure.flip (l x j))
      (fun j x => OrderFour.Pure.flip (r x j))) (meet : Overlap s t) (j : ↥B) :
    Nonempty (Opening (PlanL h A (fun x => l x j)) (PlanR h A (fun x => r x j))
      u v (fun x => f x j) (fun x => bit x.val)) := by
  apply s.opening sp j
  intro x z ne pass
  obtain ⟨d,g⟩ := meet j x z ne pass
  exact ⟨skip_back d pass.1 (t.flagL sp.symm j x z),
    skip_back g pass.2 (t.flagR sp.symm j x z)⟩

end OrderFour.Selections
