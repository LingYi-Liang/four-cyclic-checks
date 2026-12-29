import OrderFour.Track
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool} {J : ZMod N → ZMod N → Prop}

variable {p q a b u v : ℕ}
variable {α : ZMod N → Atoms.Stream p} {β : ZMod N → Atoms.Stream q}
variable {L L' : ZMod N → Finset (Fin a)} {S S' : ZMod N → Finset (Fin b)}

variable {H H' : ZMod N → ZMod N → Finset (Fin a)}
variable {G G' : ZMod N → ZMod N → Finset (Fin b)}

omit [NeZero N] in
/-- Reversing the names of the axes does not change the predicate. -/
theorem Track.symm (old : Track F D R T α β H G u v) : Track F D R T β α G H v u := by
  constructor
  · intro x hx
    have past := old.each x hx
    exact ⟨past.boundR,past.boundL,fun _ hy _ hz ne no =>
      past.sep _ hy _ hz ne (fun t => no (Or.symm t))⟩
  · exact fun _ hx _ hz _ hy => (old.same _ hx _ hz _ hy).symm

omit [NeZero N] in
theorem clash_insert {x z : ZMod N} (j : Fin a) :
    (Selections.finite α L).clash 0 x z →
      (Selections.finite α (fun y => insert j (L y))).clash 0 x z := by
  rintro ⟨i,hx,hz,h⟩
  have mono (t : ZMod N) (ht : i ∈ (Selections.finite α L).tail 0 t) :
      i ∈ (Selections.finite α (fun y => insert j (L y))).tail 0 t := by
    exact mem_filter.mpr ⟨image_mono Fin.val (subset_insert j (L t)) (mem_filter.mp ht).1,Nat.zero_le _⟩
  exact ⟨i,mono x hx,mono z hz,h⟩

omit [NeZero N] in
theorem Track.line {ι : Type*} (parts : ι → Finset (ZMod N))
    (old : ∀ i, Track F D R (parts i) α β H G u v)
    (width : ∀ i, (parts i).card ∣ T.card) (cover : ∀ y ∈ T, ∃ i, y ∈ parts i)
    (j : Fin a) (fresh : ∀ x ∈ R, ∀ y ∈ T, j ∉ H x y)
    (split : ∀ i k, i ≠ k → ∀ y ∈ parts i, ∀ z ∈ parts k,
      Atoms.prefixOf (α y) j.val=Atoms.prefixOf (α z) j.val ∧ α y j.val ≠ α z j.val)
    {D' : Finset (ZMod N)} (sub : D' ⊆ D) :
    Track F D' (D' ∩ R) T α β (fun x y => insert j (H x y)) G (u+1) v := by
  constructor
  · intro x hx
    have mx := (mem_inter.mp hx).2
    refine ⟨?_,?_,?_⟩
    · intro y hy
      obtain ⟨i,hi⟩ := cover _ hy
      rw [card_insert_of_notMem (fresh _ mx _ hy),((old i).each x mx).boundL _ hi]
    · intro y hy
      obtain ⟨i,hi⟩ := cover _ hy
      exact ((old i).each x mx).boundR _ hi
    · apply History.advance (fun _ : ι => disjointTests α β (H x) (G x))
        (fun i => ((old i).each x mx).sep) sub width
      intro y hy z hz bad
      obtain ⟨i,yi⟩ := cover _ hy
      obtain ⟨k,zk⟩ := cover _ hz
      by_cases eq : i=k
      · subst k
        exact ⟨i,yi,zk,fun t => bad (Or.imp_left (clash_insert j) t)⟩
      · obtain ⟨equal,ne⟩ := split i k eq y yi z zk
        exact (bad (Or.inl ⟨j.val,
          mem_filter.mpr ⟨mem_image_of_mem Fin.val (mem_insert_self _ _),Nat.zero_le _⟩,
          mem_filter.mpr ⟨mem_image_of_mem Fin.val (mem_insert_self _ _),Nat.zero_le _⟩,equal,ne⟩)).elim
  · intro x hx z hz y hy
    obtain ⟨i,yi⟩ := cover _ hy
    obtain ⟨left,right⟩ := (old i).same _ (mem_inter.mp hx).2 _ (mem_inter.mp hz).2 _ yi
    exact ⟨congrArg (insert j) left,right⟩

end OrderFour.History
