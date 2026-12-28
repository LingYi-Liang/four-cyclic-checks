import OrderFour.Circuit
import OrderFour.Halving
import OrderFour.Bridge

/- Consequences of the filtered Gram equation. Each retained entry
is a unit and the matrix is square, so its support is a union of
disjoint 2 by 2 blocks. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Filtering
open Finset Rect
variable {N : ℕ} {A B : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {live : ZMod N → Finset (ZMod N)} {k : ℕ}

def Orth (A B : Finset (ZMod N)) (G : ZMod N → ZMod N → ℂ) :=
  ∀ u ∈ B, ∀ v ∈ B, (∑ x ∈ A, G x u * star (G x v)) =
    if u=v then (2:ℂ) else 0

variable {G : ZMod N → ZMod N → ℂ}

theorem Orth.reverse (h : Orth A B G) (eq : A.card=B.card) :
    Orth B A (fun u x => G x u) := by
  classical
  let e : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa using eq)
  let P : Matrix A A ℂ := fun i j => G j.val (e i).val
  let Q : Matrix A A ℂ := fun j i => star (G j.val (e i).val)
  have right : P * ((2:ℂ)⁻¹ • Q) = 1 := by
    rw [Matrix.mul_smul]
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.one_apply]
    have v := h _ (e i).property _ (e j).property
    rw [← sum_coe_sort A] at v
    unfold P Q
    rw [v]
    by_cases s : i=j
    · subst j; norm_num
    · have ne : (e i).val ≠ (e j).val := fun t => s (e.injective (Subtype.ext t))
      simp [s,ne]
  have left : ((2:ℂ)⁻¹ • Q) * P = 1 := mul_eq_one_comm.mp right
  rw [Matrix.smul_mul] at left
  intro x hx z hz
  let i : ↥A := ⟨x,hx⟩
  let j : ↥A := ⟨z,hz⟩
  have e0 := congrArg (fun V : Matrix A A ℂ => V j i) left
  change ((2:ℂ)⁻¹ • (Q*P)) j i = (1 : Matrix A A ℂ) j i at e0
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.one_apply] at e0
  have v : (∑ k, Q j k * P k i) = ∑ y ∈ B, G x y * star (G z y) := by
    rw [← sum_coe_sort B]
    exact Fintype.sum_equiv e _ _ fun _ => mul_comm _ _
  rw [v] at e0
  have e1 := congrArg (fun a : ℂ => 2*a) e0
  rw [← mul_assoc,mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_mul] at e1
  have ji : j=i ↔ x=z := by simp [i,j,eq_comm]
  simpa only [ji,mul_ite,mul_one,mul_zero] using e1

def fibre (A : Finset (ZMod N)) (live : ZMod N → Finset (ZMod N)) (u : ZMod N) :=
  A.filter fun x => u ∈ live x

structure Sparse (A B : Finset (ZMod N)) (F : ZMod N → ZMod N → ℂ)
    (live : ZMod N → Finset (ZMod N)) : Prop where
  flat : Flat A B F
  inside : ∀ x ∈ A, live x ⊆ B
  size : A.card=B.card
  test : Orth A B (restrict F live)

theorem Run.sparse (run : Run A B F (start A B) (finish A live k)) (f : Pairing A B F)
    (pos : 0 < k) (size : A.card=2*k) (sub : ∀ x ∈ A, live x ⊆ B) : Sparse A B F live :=
  ⟨f.row,sub,f.eq,fun _ hu v _ => run.orthogonal f pos size hu v⟩

theorem Sparse.column (s : Sparse A B F live) {u} (hu : u ∈ B) :
    (fibre A live u).card = 2 := by
  have v := s.test u hu u hu
  rw [if_pos rfl] at v
  have e : (∑ x ∈ A, restrict F live x u * star (restrict F live x u)) =
      ((fibre A live u).card:ℂ) := by
    have val : ((fibre A live u).card:ℂ) = ∑ _x ∈ fibre A live u, (1:ℂ) := by simp
    rw [val,fibre,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : u ∈ live x
    · rw [restrict,if_pos h,if_pos h,s.flat.unit]
    · simp [restrict,h]
  rw [e] at v
  exact_mod_cast v

theorem Sparse.row (s : Sparse A B F live) {x} (hx : x ∈ A) :
    (live x).card = 2 := by
  have v := s.test.reverse s.size x hx x hx
  rw [if_pos rfl] at v
  have e : (∑ y ∈ B, restrict F live x y * star (restrict F live x y)) =
      ((live x).card:ℂ) := by
    have he : B.filter (fun y => y ∈ live x) = live x := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (s.inside _ hx)]
    calc
      _ = ∑ _y ∈ B.filter (fun y => y ∈ live x), (1:ℂ) := by
        rw [sum_filter]
        refine sum_congr rfl fun y _ => ?_
        by_cases h : y ∈ live x
        · rw [restrict,if_pos h,if_pos h,s.flat.unit]
        · simp [restrict,h]
      _ = _ := by simp [he]
  rw [e] at v
  exact_mod_cast v

theorem Sparse.follow (s : Sparse A B F live) {x z u} (hx : x ∈ A) (hz : z ∈ A)
    (ne : x ≠ z) (xu : u ∈ live x) (zu : u ∈ live z) :
    ∃ v, u ≠ v ∧ live x = {u,v} ∧ live z = {u,v} ∧
      F x u * star (F z u) + F x v * star (F z v) = 0 := by
  obtain ⟨v,w,vw,e⟩ := card_eq_two.mp (s.row hx)
  obtain ⟨v,uv,t⟩ : ∃ v, u ≠ v ∧ live x = {u,v} := by
    rw [e,mem_insert,mem_singleton] at xu
    rcases xu with rfl|rfl
    · exact ⟨_,vw,e⟩
    · exact ⟨_,vw.symm,e.trans (Finset.pair_comm _ _)⟩
  have r := s.test.reverse s.size x hx z hz
  rw [if_neg ne] at r
  have h : (∑ y ∈ live x, restrict F live x y * star (restrict F live z y)) = 0 := by
    refine Eq.trans (sum_subset (s.inside x hx) fun y _ no => ?_) r
    simp [restrict,no]
  have xv : v ∈ live x := by rw [t];simp
  rw [t,sum_pair uv,restrict,if_pos xu,restrict,if_pos zu,restrict,if_pos xv] at h
  have zv : v ∈ live z := by
    by_contra bad
    rw [restrict,if_neg bad,star_zero,mul_zero,add_zero] at h
    exact mul_ne_zero (s.flat.ne x u) (star_ne_zero.mpr (s.flat.ne z u)) h
  rw [restrict,if_pos zv] at h
  have lz : live z = {u,v} := by
    symm
    exact eq_of_subset_of_card_le (s:={u,v}) (t:=live z) (by
      intro t ht
      rcases mem_insert.mp ht with rfl|he
      · exact zu
      · rwa [mem_singleton.mp he]) (by simp [s.row hz,uv])
  exact ⟨v,uv,t,lz,h⟩

end OrderFour.Filtering
