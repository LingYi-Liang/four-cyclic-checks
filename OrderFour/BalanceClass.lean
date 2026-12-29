import OrderFour.Aligned
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {X : Type} {p q : ℕ} {D S T : Finset X}
variable {c : X → Fin p} {h : X → Fin q} {w : X → ℤ}

def Balanced (S : Finset X) (c : X → Fin p) :=
  ∀ u v, (S.filter fun x => c x=u).card=(S.filter fun x => c x=v).card

theorem constant_sum {u : Fin p} {a : ℤ} (eq : ∀ x ∈ S, w x=a) :
    (∑ x ∈ S with c x=u, w x) =
      ((S.filter (fun x => c x=u)).card:ℤ)*a := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => eq x (mem_filter.mp hx).1

theorem equal_plain (t : EqualCounts S c w) {a : ℤ} (ne : a≠0)
    (eq : ∀ x ∈ S, w x=a) : Balanced S c := by
  intro i j
  have r := t i j
  rw [constant_sum eq,constant_sum eq] at r
  exact Int.ofNat_inj.mp (mul_right_cancel₀ ne r)

theorem classes [DecidableEq X] (all : Balanced D c) (weighted : EqualCounts D c w)
    (dis : Disjoint S T) (un : D=S ∪ T) {a b : ℤ} (ne : a≠b)
    (s : ∀ x ∈ S, w x=a) (t : ∀ x ∈ T, w x=b) : Balanced S c ∧ Balanced T c := by
  subst D
  have dj (i) : Disjoint (S.filter (fun x => c x=i)) (T.filter (fun x => c x=i)) :=
    dis.mono (filter_subset _ _) (filter_subset _ _)
  have each (i j) :
      (S.filter fun x => c x=i).card=(S.filter fun x => c x=j).card ∧
      (T.filter fun x => c x=i).card=(T.filter fun x => c x=j).card := by
    have one := all i j
    have two := weighted i j
    rw [filter_union,filter_union,card_union_of_disjoint (dj i),
      card_union_of_disjoint (dj j)] at one
    rw [filter_union,filter_union,sum_union (dj i),sum_union (dj j),
      constant_sum s,constant_sum t,constant_sum s,constant_sum t] at two
    let u := fun i => ((S.filter fun x => c x=i).card:ℤ)
    let v := fun i => ((T.filter fun x => c x=i).card:ℤ)
    have e : u i+v i=u j+v j := by dsimp only [u,v];exact_mod_cast one
    have h : (u i-u j)*(a-b)=0 := by
      change u i*a+v i*b=u j*a+v j*b at two
      linear_combination two - b*e
    have d := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ne))
    have r : (S.filter fun x => c x=i).card=(S.filter fun x => c x=j).card :=
      Int.ofNat_inj.mp d
    exact ⟨r,by omega⟩
  exact ⟨fun i j => (each i j).1,fun i j => (each i j).2⟩

theorem Balanced.copies (h : Balanced S c) (i : Fin p) :
    S.card=p*(S.filter fun x => c x=i).card := by
  have total := card_eq_sum_card_fiberwise (f:=c) (s:=S) (t:=univ) (fun _ _ => mem_univ _)
  rwa [sum_const_nat (fun k _ => h k i),card_univ,Fintype.card_fin] at total

theorem Balanced.has (h : Balanced S c) (ne : S.Nonempty) (i) : ∃ x ∈ S, c x=i := by
  have m : (S.filter fun x => c x=i).Nonempty := by
    by_contra no
    have e := h.copies i
    rw [not_nonempty_iff_eq_empty.mp no,card_empty,mul_zero] at e
    exact (card_pos.mpr ne).ne' e
  obtain ⟨x,hx⟩ := m
  exact ⟨x,mem_filter.mp hx⟩

theorem Balanced.avoids (b : Balanced S c) (ne : S.Nonempty) (hp : 2<p)
    (i j : Fin p) : ∃ x ∈ S, c x≠i ∧ c x≠j := by
  obtain ⟨k,_,diff⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin p)).card<(univ : Finset (Fin p)).card by
      rw [card_univ,Fintype.card_fin];exact lt_of_le_of_lt card_le_two hp)
  obtain ⟨x,hx,e⟩ := b.has ne k
  exact ⟨x,hx,by simpa [e] using diff⟩

theorem forced_fixed [DecidableEq X] (bs : Balanced S c) (bt : Balanced T c) (sn : S.Nonempty)
    (tn : T.Nonempty) (hp : 2<p)
    (no : ∀ x ∈ S, ∀ z ∈ T, c x≠c z → h x=h z) :
    ∃ i, ∀ x ∈ S ∪ T, h x=i := by
  obtain ⟨x,hx⟩ := sn
  have val (y) (hy : y ∈ S) : h y=h x := by
    obtain ⟨z,hz,d,e⟩ := bt.avoids tn hp (c y) (c x)
    exact (no _ hy _ hz d.symm).trans (no _ hx _ hz e.symm).symm
  refine ⟨h x,fun y hy => ?_⟩
  rcases mem_union.mp hy with m|m
  · exact val y m
  obtain ⟨z,hz,d,_⟩ := bs.avoids ⟨x,hx⟩ hp (c y) (c y)
  exact (no _ hz _ m d).symm.trans (val _ hz)

end OrderFour.Advance
