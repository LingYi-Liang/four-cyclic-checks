import OrderFour.Release
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

variable [NeZero q] {a : Counts} {f : Groups q} {b : Fin q → Counts}
variable (step : Release a b f) (inv : Invariant a) (current : Live a (f 0))

omit [NeZero q] in
theorem scale_count (d : Fin q → ℤ) {x : ℤ} (total : ∑ i, d i=x)
    (const : ∀ i j, d i=d j) (i) : x=q*d i := by
  rw [← total,sum_congr rfl (fun j _ => const j i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

omit [NeZero q] in
theorem other_digit (big : 1<q) (i : Fin q) : ∃ j, j≠i := by
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr big
  exact exists_ne _

omit [NeZero q] in
theorem divide_mod (odd : Odd q) {x : ℤ} (even : ((q:ℤ)*x)%4=2) : x%4=2 := by
  have := Nat.odd_iff.mp odd
  rw [Int.mul_emod] at even
  rcases show (q:ℤ)%4=1 ∨ (q:ℤ)%4=3 by omega with h|h <;>
    rw [h] at even <;> omega

omit [NeZero q] in
theorem divide_parity (odd : Odd q) {x y : ℤ}
    (even : ((q:ℤ)*x)%2=((q:ℤ)*y)%2) : x%2=y%2 := by
  have e : (q:ℤ)%2=1 := by have := Nat.odd_iff.mp odd;omega
  rw [Int.mul_emod,Int.mul_emod (q:ℤ) y,e,one_mul,one_mul] at even
  omega

include step inv current

theorem Release.uniform (sep : OddSep b) (const : ∀ i j, (b i).h1=(b j).h1)
    (i : Fin q) : Invariant (b i) ∧ Live (b i) (pool f) := by
  obtain ⟨z,w,c,nz,col⟩ := (step.both current sep).1
  have even (u v) := (step.column z w c nz u v).even col
  have flat (u v) : (b u).l1=(b v).l1 ∧ (b u).l2=(b v).l2 ∧ (b u).l3=(b v).l3 := by
    have h := (even u v).1 (by simp only [delta,const u v,sub_self])
    simp only [delta,sub_eq_zero] at h
    exact h
  have same (u v) : (b u).h2=(b v).h2 := by
    have h := (step.column z w c nz u v).1
    simp only [delta,const u v] at h
    omega
  have e1 := scale_count (fun j => (b j).h1) step.h1 const i
  have e2 := scale_count (fun j => (b j).h2) step.h2 same i
  have l1 := scale_count (fun j => (b j).l1) step.l1 (fun j k => (flat j k).1) i
  have l2 := scale_count (fun j => (b j).l2) step.l2 (fun j k => (flat j k).2.1) i
  have l3 := scale_count (fun j => (b j).l3) step.l3 (fun j k => (flat j k).2.2) i
  have pos : 0 < (q:ℤ) := by exact_mod_cast NeZero.pos q
  have div := divide_mod step.odd (x:=(b i).h1) (by rw [← e1];exact inv.mod4)
  have hy : 0 < (b i).h1 :=
    pos_of_mul_pos_right (show 0 < (q:ℤ)*(b i).h1 by rw [← e1];exact inv.positive) pos.le
  have live : Invariant (b i) := by
    refine ⟨hy,div,mul_left_cancel₀ pos.ne' (e1.symm.trans (inv.equal.trans e2)),?_,
      mul_left_cancel₀ pos.ne' (l1.symm.trans (inv.opposite.trans l3)),?_⟩
    · exact pos_of_mul_pos_right (show 0 < (q:ℤ)*(b i).l1 by rw [← l1];exact inv.odd_part) pos.le
    have congr : a.l2%2=a.l1%2 := by have := inv.parity;have := inv.mod4;omega
    rw [l2,l1] at congr
    have := divide_parity step.odd congr
    omega
  refine ⟨live,persist (linear_E f) (fun v => (step.row sep v).1) step.odd current.e,
    persist (linear_O f) (fun v => (step.row sep v).2) step.odd current.o,?_⟩
  intro v
  have ht : a.l2>0 := by rw [l2];exact mul_pos pos v
  obtain ⟨j,ne⟩ := other_digit step.big i
  have s : TwoSep b := ⟨j,i,ne,Or.inl (by rw [const j i];exact hy),v⟩
  exact persist_T (step.second s) (current.t ht)

end OrderFour.Ternary
