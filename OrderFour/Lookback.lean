import OrderFour.ForcedHalves

/- Decisions on positions reached before the reverse first split
can be transferred without first establishing the simultaneous-skip
conclusion. This avoids a circular use of Mutual. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling Filtering
open scoped Classical
variable {p q u v : ℕ} [NeZero p] [NeZero q] {X : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {g : X → Bool}

theorem Walk.reachable {a b} (path : Walk P Q a b)
    (hp : 3≤p) (hq : 3≤q) (cp : Nat.Coprime p q)
    (good : ∀ i, Valid P Q (side univ g i) 0 0 u v) :
    Two P Q u v a b g ∧ Reach P.seq Q.seq u v 2 a b := by
  induction path with
  | root =>
    have r : Two P Q u v [] [] g := by
      refine ⟨Nat.zero_le _,Nat.zero_le _,?_⟩
      rw [show current P Q [] [] = univ from root_bucket _ _]
      exact good
    exact ⟨r,.root (r.local_data (by omega) (by omega) cp)⟩
  | lp _ fix ih =>
    have z := ih.1.skip (by omega) fix
    exact ⟨z,.ls ih.2 fix (z.local_data (by omega) (by omega) cp)⟩
  | lq _ fix ih =>
    have z := ih.1.swap.skip (by omega) fix
    exact ⟨z.swap,.rs ih.2 fix (z.swap.local_data (by omega) (by omega) cp)⟩
  | bp _ act ih =>
    have z := fun j => ih.1.split act j
    exact ⟨z _,.lb ih.2 (fun j => (z j).local_data (by omega) (by omega) cp) _⟩
  | bq _ act ih =>
    have z := fun i => ih.1.swap.split act i
    exact ⟨(z _).swap,.rb ih.2 (fun i => (z i).swap.local_data (by omega) (by omega) cp) _⟩

omit [NeZero p] in
theorem chosen_mono {a b : Trace p} {k} (le : a <:+ b) : chosen k a ⊆ chosen k b := by
  intro i hi
  obtain ⟨_,w,wl,j,sub⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,w,wl,j,sub.trans le⟩

omit [NeZero p] [Fintype X] in
theorem carry_decision {P P' : Plan X p} {x : X} {m n : ℕ}
    (compatible : trace P x m <:+ trace P' x n ∨
      trace P' x n <:+ trace P x m)
    {k} (i : Fin k) (le : i.val < m) (le' : i.val < n) (test : i.val ∈ P.marks x) :
    i.val ∈ P'.marks x := by
  have transfer (s : trace P x m <:+ trace P' x n) : i.val ∈ P'.marks x :=
    ((trace_mem P' x n i).mp (chosen_mono s ((trace_mem P x m i).mpr ⟨le,test⟩))).2
  rcases compatible with s|s
  · exact transfer s
  have pre (r : Plan X p) (j l : ℕ) (l1 : j ≤ l) : trace r x j <:+ trace r x l := by
    induction l with
    | zero => rw [show j=0 by omega]
    | succ l ih =>
      rcases lt_or_eq_of_le l1 with a|a
      · exact (ih (by omega)).trans (List.suffix_cons _ _)
      · rw [a]
  have mn : n ≤ m := by simpa only [trace_length] using s.length_le
  have equal : trace P x n=trace P' x n := by
    have h1 := List.suffix_iff_eq_drop.mp (pre P n m mn)
    have h2 := List.suffix_iff_eq_drop.mp s
    simp only [trace_length] at h1 h2
    exact h1.trans h2.symm
  exact ((trace_mem P' x n i).mp (equal ▸ (trace_mem P x n i).mpr ⟨le',test⟩)).2

omit [NeZero p] [NeZero q] [Fintype X] in
theorem common_flag
    {α : X → Atoms.Stream p} {β : X → Atoms.Stream q} {M H}
    (r : Readings p q u v 2 M H) (x : X)
    {P P' : Plan X p} {Q Q' : Plan X q} {m n l j}
    (ax : P.seq = α) (ax' : P'.seq=α) (bx : Q.seq=β) (bx' : Q'.seq=β)
    (a : H (trace P x m) (trace Q x l)) (b : H (trace P' x n) (trace Q' x j))
    {k} (i : Fin k) (f : i.val<m) (g : i.val<n) (sel : i.val ∈ P.marks x) :
    i.val ∈ P'.marks x := by
  have v1 : digits (trace Q x l) <:+ prefixOf (β x) (l+j) := by
    rw [trace_digits,bx]; exact prefix_suffix _ (by omega)
  have v2 : digits (trace Q' x j) <:+ prefixOf (β x) (l+j) := by
    rw [trace_digits,bx'];exact prefix_suffix _ (by omega)
  apply carry_decision _ i f g sel
  rcases Nat.le_total m n with le|le
  · exact Or.inl (r.leftConsistent a b (by
      unfold Before;rw [trace_digits,trace_digits,ax,ax']; exact prefix_suffix _ le) v1 v2)
  · exact Or.inr (r.leftConsistent b a (by
      unfold Before;rw [trace_digits,trace_digits,ax,ax']; exact prefix_suffix _ le) v2 v1)

omit [NeZero p] [NeZero q] [Fintype X] in
theorem common_flag_right
    {α : X → Atoms.Stream p} {β : X → Atoms.Stream q} {M H}
    (r : Readings q p v u 2 M H) (x : X)
    {P P' : Plan X p} {Q Q' : Plan X q} {m n l j}
    (ax : P.seq = α) (ax' : P'.seq=α) (bx : Q.seq=β) (bx' : Q'.seq=β)
    (a : H (trace Q x l) (trace P x m)) (b : H (trace Q' x j) (trace P' x n))
    {k} (i : Fin k) (f : i.val<m) (g : i.val<n) (sel : i.val ∈ P.marks x) :
    i.val ∈ P'.marks x := by
  have v1 : digits (trace Q x l) <:+ prefixOf (β x) (l+j) := by
    rw [trace_digits,bx]; exact prefix_suffix _ (by omega)
  have v2 : digits (trace Q' x j) <:+ prefixOf (β x) (l+j) := by
    rw [trace_digits,bx'];exact prefix_suffix _ (by omega)
  apply carry_decision _ i f g sel
  rcases Nat.le_total m n with le|le
  · exact Or.inl (r.rightConsistent a b (by
      unfold Before;rw [trace_digits,trace_digits,ax,ax']; exact prefix_suffix _ le) v1 v2)
  · exact Or.inr (r.rightConsistent b a (by
      unfold Before;rw [trace_digits,trace_digits,ax,ax']; exact prefix_suffix _ le) v2 v1)

end OrderFour.Selections
