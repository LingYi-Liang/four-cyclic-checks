import OrderFour.SignedPeak
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N p q : ℕ} {R : Finset (ZMod N)}
variable {d : ZMod N → Fin p} {s : ZMod N → Fin q} {v : ZMod N → ℤ}

variable {w : ZMod N → ℤ}


variable {S T : Finset (ZMod N)}

theorem peak_union (hp : 2<p) (u : R=S ∪ T) (dj : Disjoint S T)
    (first : OnePeak S d) (second : OnePeak T d) (uniform : Balanced R d) :
    Balanced S d := by
  obtain ⟨i,a,b,pos,eq⟩ := first
  obtain ⟨j,c,e,nn,h⟩ := second
  obtain ⟨k,ki,kj⟩ := outside_letter hp i j
  have sum (u0) : counts R d u0=counts S d u0+counts T d u0 := by
    unfold counts
    rw [u,filter_union,card_union_of_disjoint
      (dj.mono (filter_subset _ _) (filter_subset _ _)),Nat.cast_add]
  have agree : counts R d i=counts R d k := by
    unfold counts;rw [uniform i k]
  rw [sum,sum,eq,eq,h,h,if_pos rfl,if_neg ki,if_neg kj] at agree
  have bz : b=0 := by split at agree <;> omega
  intro x y
  have val : counts S d x=counts S d y := by rw [eq,eq,bz];simp
  exact Int.ofNat_inj.mp val

theorem all_letters (odd : R.card%2=1) (sign : ∀ x, v x=1 ∨ v x= -1)
    (same : EqualCounts R d v) (i : Fin p) :
    ∃ x ∈ R, d x=i := by
  by_contra! no
  have h := signed_total same i
  rw [filter_eq_empty_iff.mpr no,sum_empty,mul_zero] at h
  let S := R.filter fun x => v x=1
  let T := R.filter fun x => v x≠1
  have un : R=S ∪ T := (filter_union_filter_not_eq _ _).symm
  have dis : Disjoint S T := disjoint_left.mpr fun _ h k => (mem_filter.mp k).2 (mem_filter.mp h).2
  have z := sign_total dis un (v:=v) (a:=1) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hx => (sign _).resolve_left (mem_filter.mp hx).2)
  have n := congrArg Finset.card un
  rw [card_union_of_disjoint dis] at n
  omega

/-- Two disjoint sets each using every letter cannot be hidden
from each other by crosses with two different centres. -/
theorem across_full (hp : 2<p) (hq : 2<q)
    (right : ∀ j, ∃ x ∈ S, s x=j)
    (other : ∀ i, ∃ x ∈ T, d x=i) :
    ∃ x ∈ S, ∃ z ∈ T, d x≠d z ∧ s x≠s z := by
  by_contra! no
  let i : Fin p := ⟨0,by omega⟩
  obtain ⟨j,diff,_⟩ := outside_letter hp i i
  obtain ⟨x,hx,e⟩ := other i
  obtain ⟨y,hy,f⟩ := other j
  obtain ⟨k,a,b⟩ := outside_letter hq (s x) (s y)
  obtain ⟨u,hu,hk⟩ := right k
  have p : d u=d x := by by_contra h;exact a (hk.symm.trans (no u hu x hx h))
  have q : d u=d y := by by_contra h;exact b (hk.symm.trans (no u hu y hy h))
  exact diff (f.symm.trans (q.symm.trans (p.trans e)))

end OrderFour.Advance
