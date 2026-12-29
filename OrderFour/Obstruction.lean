import OrderFour.NoSplit
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {a : Trace p} {b : Trace q}
variable {g f : X → Bool}

theorem blocked (hp : 3 ≤ p) (two : Two P Q u v a b g)
    (nc : ¬Constant P (current P Q a b) a.length)
    (hf : ∃ j, Constant P (side (current P Q a b) g j) a.length) :
    Stuck (fun w => mass P.seq Q.seq w (digits b)) a := by
  let pop := current P Q a b
  have next (i : Fin p) : mass P.seq Q.seq (i::digits a) (digits b) =
      (child P pop a.length i).card :=
    congrArg Finset.card (current_next P Q a b i true)
  constructor
  · intro i fixed
    apply nc
    refine ⟨i,fun x hx => ?_⟩
    by_contra bad
    have e := fixed.2 _ bad
    change mass P.seq Q.seq (P.seq x a.length::digits a) _ = 0 at e
    rw [next] at e
    have hne : (child P pop a.length (P.seq x a.length)).Nonempty :=
      ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    exact (card_pos.mpr hne).ne' e
  · obtain ⟨j,i,hi⟩ := hf
    intro eq
    have le : (side pop g j).card ≤ (child P pop a.length i).card :=
      card_le_card (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,hi x hx⟩)
    have sum := bucket_sum P.seq Q.seq (digits a) (digits b)
    change ∑ z, mass P.seq Q.seq (z::digits a) (digits b) = (current P Q a b).card at sum
    have hsum : p * (child P pop a.length i).card = 2*(p^(u-weight a)*q^(v-weight b)) := by
      have t : (∑ _j : Fin p, (child P pop a.length i).card) =
          ∑ z, mass P.seq Q.seq (z::digits a) (digits b) := by
        rw [← next]
        exact sum_congr rfl fun j _ => eq i j
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sum,two.count,
        mul_assoc] at t
      exact t
    rw [(two.valid j).size] at le
    exact Readout.halfObstruction p _ _ hp
      (Nat.mul_pos (Nat.pow_pos (NeZero.pos p)) (Nat.pow_pos (NeZero.pos q))) le hsum

omit [Fintype X] in
theorem Mutual.paired [DecidableEq X] (h : Mutual P Q s d e u v g f) :
    OrderFour.Uniform.Paired f s :=
  pair_targets g f h.good (fun _ hx _ hy c d =>
    (h.pair _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
      (by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2]; decide) c d).1)

def AtPair (P : Plan X p) (Q : Plan X q) (u v : ℕ) (a : Trace p) (b : Trace q)
    (g f : X → Bool) :=
  Mutual P Q (current P Q a b) a.length b.length (u-weight a) (v-weight b) g f

def Finished (P : Plan X p) (Q : Plan X q) (a : Trace p) (b : Trace q)
    (f : X → Bool) [DecidableEq X] :=
  (∀ x ∈ current P Q a b, ∀ y ∈ current P Q a b, f x=f y) ∨
    (Stuck (fun i => mass P.seq Q.seq i (digits b)) a ∧
     Stuck (fun j => mass P.seq Q.seq (digits a) j) b ∧
     OrderFour.Uniform.Paired f (current P Q a b))

theorem stop [DecidableEq X] (hp : 3 ≤ p) (hq : 3 ≤ q) (two : Two P Q u v a b g)
    (agree : AtPair P Q u v a b g f)
    (al : ¬Active P (current P Q a b) a.length)
    (ar : ¬Active Q (current P Q a b) b.length)
    (nl : ¬Constant P (current P Q a b) a.length)
    (nr : ¬Constant Q (current P Q a b) b.length) :
    Finished P Q a b f := by
  unfold AtPair at agree
  by_cases var : Different (current P Q a b) f
  · have left := agree.half (by omega) (by omega) var al ar nl nr
    have right := agree.swap.half (by omega) (by omega) var ar al nr nl
    refine Or.inr ⟨blocked hp two nl left,?_,agree.paired⟩
    have e : current Q P b a=current P Q a b := bucket_swap _ _ _ _
    have same : (fun j => mass P.seq Q.seq (digits a) j) =
        (fun j => mass Q.seq P.seq j (digits a)) :=
      funext fun _ => congrArg Finset.card (bucket_swap _ _ _ _)
    rw [same]
    exact blocked hq two.swap (by rwa [e]) (by rwa [e])
  · left
    exact fun x hx y hy => Classical.byContradiction fun ne => var ⟨x,hx,y,hy,ne⟩

end OrderFour.Selections
