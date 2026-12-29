import OrderFour.Pool
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}

def side (s : Finset X) (group : X → Bool) (j : Bool) :=
  s.filter fun x => group x = j

theorem split_card (s : Finset X) (group : X → Bool) :
    (side s group false).card+(side s group true).card=s.card := by
  have eq : side s group true = s.filter (fun x => ¬ group x = false) := by
    ext x
    rw [side,mem_filter,mem_filter]
    cases group x <;> simp
  rw [eq]
  exact card_filter_add_card_filter_not _

theorem pair_targets [DecidableEq X] (group bit : X → Bool)
    (valid : ∀ j, Valid P Q (side s group j) d e u v)
    (agree : ∀ x ∈ side s group false, ∀ y ∈ side s group true,
      ¬P.clash d x y → ¬Q.clash e x y → bit x = bit y) :
    OrderFour.Uniform.Paired bit s := by
  let U := P.keys s d
  let V := Q.keys s e
  let I := Options U × Options V
  let idx := (Fintype.equivFin I).symm
  choose out spec using fun j (i : I) =>
    ((valid j).exact (extend U i.1) (extend V i.2)).exists
  let F (j) (i) := out j (idx i)
  let m := p^(U.card-u)*q^(V.card-v)
  have mp : 0 < m := Nat.mul_pos (Nat.pow_pos (NeZero.pos _)) (Nat.pow_pos (NeZero.pos _))
  have count (j) (x) (hx : x ∈ side s group j) :
      (univ.filter fun i => F j i=x).card = m := by
    have xs : x ∈ s := (mem_filter.mp hx).1
    let Z := event P U d x ×ˢ event Q V e x
    have iff (i) : F j i=x ↔ idx i ∈ Z := by
      constructor
      · intro eq
        have o := spec j (idx i)
        change F j i ∈ _ ∧ P.pass _ (F j i) _ ∧ Q.pass _ (F j i) _ at o
        rw [eq] at o
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,o.2.1⟩,mem_filter.mpr ⟨mem_univ _,o.2.2⟩⟩
      · intro mem
        obtain ⟨l,r⟩ := mem_product.mp mem
        exact (valid j).unique _ _ (spec j (idx i)) ⟨hx,(mem_filter.mp l).2,(mem_filter.mp r).2⟩
    have size : Z.card=m := by
      unfold Z
      rw [card_product,event_count _ _ _ _ (P.subkeys _ _ xs),
        event_count _ _ _ _ (Q.subkeys _ _ xs),(valid j).left _ hx,(valid j).right _ hx]
    rw [← size]
    apply card_bij (fun i _ => idx i)
    · exact fun i h => (iff i).mp (mem_filter.mp h).2
    · exact fun _ _ _ _ h => idx.injective h
    · intro z hz
      obtain ⟨i,rfl⟩ := idx.surjective z
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(iff i).mpr hz⟩,rfl⟩
  have no (j) (x) (hx : group x ≠ j) : (univ.filter fun i => F j i=x).card = 0 := by
    apply card_eq_zero.mpr
    apply filter_false_of_mem
    intro i _ he
    exact hx (he ▸ (show group (F j i)=j from (mem_filter.mp (spec j (idx i)).1).2))
  refine ⟨Fintype.card I,m,F false,F true,mp,?_,?_⟩
  · intro i
    obtain ⟨a,pa,qa⟩ := spec false (idx i)
    obtain ⟨b,pb,qb⟩ := spec true (idx i)
    exact ⟨(mem_filter.mp a).1,(mem_filter.mp b).1,
      agree _ a _ b (fun h => conflict h pa pb) (fun h => conflict h qa qb)⟩
  · intro x hx
    cases g : group x with
    | false =>
      rw [count false x (mem_filter.mpr ⟨hx,g⟩),no true x (by simp [g])]
      simp
    | true =>
      rw [count true x (mem_filter.mpr ⟨hx,g⟩),no false x (by simp [g])]
      simp

end OrderFour.Selections
