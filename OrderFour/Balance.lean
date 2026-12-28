import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Field.Basic

/- Uniformity at each selected digit under every physical parent.
Replacing just one selected digit cannot change its own parent.
All selected positions are indexed together, across all axes. -/
set_option autoImplicit false
namespace OrderFour.Balance
open Finset
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
variable {r : I → ℕ} {P : I → Type*}
variable {key : X → (i : I) → Fin (r i)} {par : (i : I) → X → P i}

structure Complete (key : X → (i : I) → Fin (r i)) (par : (i : I) → X → P i) : Prop where
  count : Fintype.card X = ∏ i, r i
  hit : ∀ x y, x ≠ y → ∃ i, par i x = par i y ∧ key x i ≠ key y i

variable (h : Complete key par)
include h

theorem Complete.bijective : Function.Bijective key := by
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_pi]
  constructor
  · intro x y he
    by_contra ne
    obtain ⟨i,_,hi⟩ := h.hit x y ne
    exact hi (congrFun he i)
  · simpa only [Fintype.card_fin] using h.count

omit [DecidableEq I] in
theorem Complete.parent (i : I) {x y : X}
    (stay : ∀ j, j ≠ i → key x j = key y j) : par i x = par i y := by
  by_cases e : x = y
  · rw [e]
  obtain ⟨j,hj,ne⟩ := h.hit x y e
  have ji : j = i := by_contra fun w => ne (stay j w)
  subst j
  exact hj

theorem Complete.equalChildren (i : I) [DecidableEq (P i)] (t : P i) (a b : Fin (r i)) :
    (univ.filter (fun x => (par i x,key x i) = (t,a))).card =
    (univ.filter (fun x => (par i x,key x i) = (t,b))).card := by
  let e := Equiv.ofBijective key h.bijective
  let put := fun (z : Fin (r i)) (x : X) => e.symm (Function.update (key x) i z)
  have act (z : Fin (r i)) (x : X) : key (put z x) = Function.update (key x) i z :=
    e.apply_symm_apply _
  have agree (z : Fin (r i)) (x : X) : par i (put z x) = par i x :=
    h.parent i fun j hj => by rw [act,Function.update_of_ne hj]
  let s := fun z => univ.filter (fun x => (par i x,key x i) = (t,z))
  have map (z w : Fin (r i)) : Set.MapsTo (put w) ↑(s z) ↑(s w) := by
    intro x hx
    have ht := congrArg Prod.fst (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [agree,act,Function.update_self]
    exact Prod.ext ht rfl
  have inv (z w : Fin (r i)) : Set.LeftInvOn (put z) (put w) ↑(s z) := by
    intro x hx
    have hz : key x i = z := congrArg Prod.snd (mem_filter.mp hx).2
    apply h.bijective.1
    funext j
    rw [act,act]
    by_cases eq : j=i
    · subst j
      rw [Function.update_self,hz]
    · rw [Function.update_of_ne eq,Function.update_of_ne eq]
  exact card_nbij' (put b) (put a) (map a b) (map b a) (inv a b) (inv b a)

/-- The conditional character with a nontrivial root at the
selected digit has zero total, with any parent phase. -/
theorem Complete.zero {K : Type*} [Field K] (i : I) [Fintype (P i)] [DecidableEq (P i)]
    (phase : P i → K) (w : K) (unit : w^(r i)=1) (nt : w ≠ 1) :
    ∑ x, phase (par i x) * w ^ (key x i).val = 0 := by
  have sumzero : ∑ j : Fin (r i), w^j.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => w^j)]
    apply mul_right_cancel₀ (sub_ne_zero.mpr nt)
    rw [geom_sum_mul,unit,sub_self,zero_mul]
  let g := fun x => (par i x,key x i)
  rw [← sum_fiberwise univ g, Fintype.sum_prod_type]
  refine sum_eq_zero fun t _ => ?_
  by_cases hp : 0 < r i
  · let z : Fin (r i) := ⟨0,hp⟩
    let n := (univ.filter (fun x => g x = (t,z))).card
    calc
      _ = ∑ j : Fin (r i), n • (phase t * w ^ j.val) := by
        refine sum_congr rfl fun j _ => ?_
        have he : (univ.filter fun x => g x = (t,j)).card = n := h.equalChildren i t j z
        rw [← he,← sum_const]
        refine sum_congr rfl fun x hx => ?_
        have e : (par i x,key x i) = (t,j) := (mem_filter.mp hx).2
        obtain ⟨a,b⟩ := Prod.mk.inj e
        rw [a,b]
      _ = 0 := by rw [sum_nsmul, ← mul_sum,sumzero,mul_zero,nsmul_eq_mul,mul_zero]
  · exact sum_eq_zero fun j _ => (hp (lt_of_le_of_lt (Nat.zero_le _) j.isLt)).elim

end OrderFour.Balance
