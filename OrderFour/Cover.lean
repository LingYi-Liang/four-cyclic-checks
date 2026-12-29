import OrderFour.Cylinder
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}

def Exact (P : Plan X p) (Q : Plan X q) (s : Finset X) (d e : ℕ) :=
  ∀ a b, ∃! x, x ∈ s ∧ P.pass d x a ∧ Q.pass e x b

def ExactOne (P : Plan X p) (s : Finset X) (d : ℕ) :=
  ∀ a, ∃! x, x ∈ s ∧ P.pass d x a

structure Valid (P : Plan X p) (Q : Plan X q) (s : Finset X) (d e u v : ℕ) : Prop where
  left : ∀ x ∈ s, (P.tail d x).card = u
  right : ∀ x ∈ s, (Q.tail e x).card = v
  size : s.card = p^u*q^v
  separated : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → P.clash d x y ∨ Q.clash e x y

omit [NeZero p] in
theorem room (P : Plan X p) (s : Finset X) (d : ℕ) (x : X) (hx : x ∈ s) :
    (P.tail d x).card ≤ (P.keys s d).card := by
  rw [← parents_card]
  exact card_le_card (P.subkeys s d hx)

omit [NeZero p] [NeZero q] in
theorem Valid.unique (h : Valid P Q s d e u v) (a b) {x y}
    (hx : x ∈ s ∧ P.pass d x a ∧ Q.pass e x b)
    (hy : y ∈ s ∧ P.pass d y a ∧ Q.pass e y b) : x=y := by
  by_contra ne
  exact (h.separated x hx.1 y hy.1 ne).elim (fun i => conflict i hx.2.1 hy.2.1)
    (fun i => conflict i hx.2.2 hy.2.2)

theorem Valid.exact (h : Valid P Q s d e u v) : Exact P Q s d e := by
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
    exact ne (h.unique _ _ ⟨hx,(ev _ _).mp tx⟩ ⟨hy,(ev _ _).mp ty⟩)
  have total : s.biUnion E = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_biUnion dj,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
      Fintype.card_coe,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin]
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by
      rw [h.size]; exact Nat.mul_pos (Nat.pow_pos (NeZero.pos p)) (Nat.pow_pos (NeZero.pos q)))
    have ul : u ≤ U.card := (h.left x hx) ▸ room P s d x hx
    have vl : v ≤ V.card := (h.right x hx) ▸ room Q s e x hx
    have mass (y) (hy : y ∈ s) : (E y).card = p^(U.card-u) * q^(V.card-v) := by
      unfold E
      rw [card_product,event_count _ _ _ _ (P.subkeys s _ hy),
        event_count _ _ _ _ (Q.subkeys s _ hy),h.left _ hy,h.right _ hy]
    rw [sum_congr rfl mass,sum_const,nsmul_eq_mul,Nat.cast_id,h.size,mul_mul_mul_comm,
      ← pow_add,← pow_add,Nat.add_sub_of_le ul,Nat.add_sub_of_le vl]
  intro a b
  let t : Options U × Options V := (fun i => a i.val,fun i => b i.val)
  have ht := show t ∈ s.biUnion E by rw [total]; exact mem_univ _
  obtain ⟨x,hx,tx⟩ := mem_biUnion.mp ht
  obtain ⟨l,r⟩ := mem_product.mp tx
  have sol : x ∈ s ∧ P.pass d x a ∧ Q.pass e x b :=
    ⟨hx,(event_full _ _ _ _ (P.subkeys _ _ hx) a).mp l,
      (event_full _ _ _ _ (Q.subkeys _ _ hx) b).mp r⟩
  exact ⟨x,sol,fun _ hy => h.unique _ _ hy sol⟩

omit [NeZero p] [NeZero q] in
theorem Exact.symm (h : Exact P Q s d e) : Exact Q P s e d := by
  intro a b
  obtain ⟨x,hx,u⟩ := h b a
  exact ⟨x,⟨hx.1,hx.2.2,hx.2.1⟩,fun y hy => u y ⟨hy.1,hy.2.2,hy.2.1⟩⟩

omit [NeZero p] [NeZero q] in
theorem Exact.fixRight (h : Exact P Q s d e) (b) :
    ExactOne P (s.filter (fun x => Q.pass e x b)) d := by
  intro a
  obtain ⟨x,hx,uniq⟩ := h a b
  refine ⟨x,⟨mem_filter.mpr ⟨hx.1,hx.2.2⟩,hx.2.1⟩,?_⟩
  rintro y ⟨hy,t⟩
  exact uniq y ⟨(mem_filter.mp hy).1,t,(mem_filter.mp hy).2⟩

theorem ExactOne.size (one : ExactOne P s d) (cnt : ∀ x ∈ s, (P.tail d x).card=u) :
    s.card=p^u := by
  let U := P.keys s d
  let E := event P U d
  have cover : s.biUnion E = univ := by
    ext t
    obtain ⟨x,hx,_⟩ := one (extend U t)
    exact iff_of_true (mem_biUnion.mpr ⟨x,hx.1,mem_filter.mpr ⟨mem_univ _,hx.2⟩⟩) (mem_univ _)
  have dj : Set.PairwiseDisjoint (↑s : Set X) E := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro t h1 h2
    exact ne ((one (extend U t)).unique ⟨hx,(mem_filter.mp h1).2⟩ ⟨hy,(mem_filter.mp h2).2⟩)
  have h := congrArg Finset.card cover
  rw [card_biUnion dj,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at h
  have f (x) (hx : x ∈ s) : (E x).card = p^(U.card-u) := by
    rw [← cnt x hx]; exact event_count P _ d x (P.subkeys _ _ hx)
  rw [sum_congr rfl f,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  obtain ⟨x,hx,_⟩ := one (fun _ => 0)
  have le : u ≤ U.card := (cnt x hx.1) ▸ room P s d x hx.1
  apply Nat.mul_right_cancel (Nat.pow_pos (NeZero.pos p) (n:=U.card-u))
  rw [h,← pow_add,Nat.add_sub_of_le le]

end OrderFour.Selections
