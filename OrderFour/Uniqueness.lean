import OrderFour.CompletePaths
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}

theorem packing (left : ∀ x ∈ s, (P.tail d x).card = u)
    (right : ∀ x ∈ s, (Q.tail e x).card = v)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → P.clash d x y ∨ Q.clash e x y) :
    s.card ≤ p^u*q^v := by
  let U := P.keys s d
  let V := Q.keys s e
  let E := fun x => event P U d x ×ˢ event Q V e x
  have ev (x : X) (t : Options U × Options V) :
      t ∈ E x ↔ P.pass d x (extend U t.1) ∧ Q.pass e x (extend V t.2) := by
    unfold E
    rw [mem_product,event,event,mem_filter,mem_filter]
    simp
  have dj : Set.PairwiseDisjoint (↑s : Set X) E := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro t tx ty
    obtain ⟨ax,bx⟩ := (ev _ _).mp tx
    obtain ⟨ay,by'⟩ := (ev _ _).mp ty
    exact (sep _ hx _ hy ne).elim (fun e => conflict e ax ay) (fun e => conflict e bx by')
  by_cases ns : s.Nonempty
  · obtain ⟨x,hx⟩ := ns
    have ul : u ≤ U.card := (left x hx) ▸ room P s d x hx
    have vl : v ≤ V.card := (right x hx) ▸ room Q s e x hx
    have mass (y) (hy : y ∈ s) : (E y).card = p^(U.card-u) * q^(V.card-v) := by
      unfold E
      rw [card_product,event_count _ _ _ _ (P.subkeys s _ hy),
        event_count _ _ _ _ (Q.subkeys s _ hy),left _ hy,right _ hy]
    have le := card_le_univ (s.biUnion E)
    rw [card_biUnion dj,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
      Fintype.card_coe,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin,
      sum_congr rfl mass,sum_const,nsmul_eq_mul,Nat.cast_id] at le
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
      (Nat.pow_pos (NeZero.pos p) (n:=U.card-u)) (Nat.pow_pos (NeZero.pos q) (n:=V.card-v)))
    rw [mul_mul_mul_comm (p^u),← pow_add,← pow_add,Nat.add_sub_of_le ul,Nat.add_sub_of_le vl]
    exact le
  · simp [not_nonempty_iff_eq_empty.mp ns]

variable {l r : ℕ}

def finite (α : X → Atoms.Stream p) (S : X → Finset (Fin l)) : Plan X p where
  seq := α
  marks := fun x => (S x).image Fin.val

omit [NeZero p] in
theorem finite_bound (α : X → Atoms.Stream p) (S : X → Finset (Fin l)) :
    Bounded (finite α S) l := by
  intro x i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact j.isLt

omit [NeZero p] in
theorem finite_count (α : X → Atoms.Stream p) (S : X → Finset (Fin l)) (x : X) :
    ((finite α S).tail 0 x).card=(S x).card := by
  unfold Plan.tail
  rw [filter_true_of_mem (fun _ _ => Nat.zero_le _)]
  exact card_image_of_injective _ Fin.val_injective

omit [NeZero p] in
theorem finite_chosen (α : X → Atoms.Stream p) (S : X → Finset (Fin l)) (x : X) :
    S x = chosen l (trace (finite α S) x l) := by
  ext j
  rw [trace_mem,and_iff_right j.isLt]
  change _ ↔ j.val ∈ (S x).image Fin.val
  constructor
  · exact mem_image_of_mem _
  · intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    rwa [← Fin.ext eq]

variable [Fintype X] {α : X → Atoms.Stream p} {β : X → Atoms.Stream q}
variable {L K : X → Finset (Fin l)} {R S : X → Finset (Fin r)}

/-- The two-tree uniqueness theorem, giving the actual comparison
witness from cardinalities and pairwise selected first differences. -/
theorem compare (hp : 2 ≤ p) (hq : 4 < q) (cp : Nat.Coprime p q)
    (a : Valid (finite α L) (finite β R) univ 0 0 u v)
    (b : Valid (finite α K) (finite β S) univ 0 0 u v)
    (x : X) : Compared p q u v (L x) (K x) (R x) (S x) := by
  have g := readings α β u v 1 hp hq (by decide) (by decide) cp
  have ha := a.finish hp (by omega) cp (finite_bound α L) (finite_bound β R) x
  have hb := b.finish hp (by omega) cp (finite_bound α K) (finite_bound β S) x
  exact ⟨_,_,g,_,_,_,_,ha,hb,(trace_digits (finite α L) x l).trans (trace_digits (finite α K) x l).symm,
    (trace_digits (finite β R) x r).trans (trace_digits (finite β S) x r).symm,
    finite_chosen α L x,finite_chosen α K x,finite_chosen β R x,finite_chosen β S x⟩

theorem unique (hp : 2 ≤ p) (hq : 4 < q) (cp : Nat.Coprime p q)
    (a : Valid (finite α L) (finite β R) univ 0 0 u v)
    (b : Valid (finite α K) (finite β S) univ 0 0 u v) : L=K ∧ R=S :=
  ⟨funext fun x => ((compare hp hq cp a b x).same).1,
   funext fun x => ((compare hp hq cp a b x).same).2⟩

end OrderFour.Selections
