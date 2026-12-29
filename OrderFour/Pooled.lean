import OrderFour.UniformRelease
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

variable [NeZero q] {a : Counts} {f : Groups q} {b : Fin q → Counts}
variable (step : Release a b f) (inv : Invariant a) (current : Live a (f 0))

def vanished (f : Groups q) := ∀ z, z≠0 → ∀ i c, f z i c=0

def singleOdd (f : Groups q) (l : Fin 4) :=
  ¬evenColour l ∧ ∀ z w c, newColumn f z w c → c=l

theorem vanish_pool (v : vanished f) : pool f=f 0 := by
  funext i c
  exact collected (fun z => f z i c) 0 (fun z h => v z h _ _)

omit [NeZero q] in
theorem parity_sum (h : Odd q) (v : Fin q → ℤ) (i : Fin q) (x : ℤ)
    (s : ∀ z, z≠i → v z=x) :
    (∑ z, v z)%2=v i%2 := by
  have m : ∑ z, v z=v i+(q-1:ℕ)*x := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    rw [sum_congr rfl (fun j hj => s j (mem_erase.mp hj).1),
      sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  have e : ((q-1:ℕ):ℤ)%2=0 := by have := Nat.odd_iff.mp h;omega
  rw [m,Int.add_emod,Int.mul_emod,e,zero_mul,Int.zero_emod,add_zero,Int.emod_emod]

theorem preserve_vectors {l : Fin 4} (h : Odd q) (mono : singleOdd f l)
    (s : ∀ z, slope (T (f z)) (T (f 0))) (v : oddGap (E (f 0)))
    (w : oddGap (O (f 0))) : oddGap (E (pool f)) ∧ oddGap (O (pool f)) := by
  have key (z : Fin q) (hz : z≠0) (i : Fin 3) (c : Fin 4) (ne : c≠l) : f z i c=0 := by
    by_contra no
    exact ne (mono.2 z i c ⟨hz,no⟩)
  have a := mono.1
  unfold evenColour at a
  have L : l=1 ∨ l=3 := by omega
  have eq (z : Fin q) (hz : z≠0) (i : Fin 3) :
      E (f z) i=0 ∧ O (f z) i= -sign l * T (f z) i := by
    rcases L with rfl|rfl <;> norm_num [E,O,T,sign,key z hz i 0 (by decide),
      key z hz i 2 (by decide)] <;> first
      | rw [key z hz i 3 (by decide)];ring
      | rw [key z hz i 1 (by decide)];ring
  constructor
  · obtain ⟨i,j,d⟩ := v
    refine ⟨i,j,?_⟩
    rw [linear_E f i,linear_E f j,collected _ 0 (fun z hz => (eq z hz i).1),
      collected _ 0 (fun z hz => (eq z hz j).1)]
    exact d
  · obtain ⟨i,j,d⟩ := w
    refine ⟨i,j,?_⟩
    rw [linear_O f i,linear_O f j,← sum_sub_distrib]
    apply Eq.trans _ d
    apply parity_sum h (fun z => O (f z) i-O (f z) j) 0
      (-sign l*(T (f 0) i-T (f 0) j))
    intro z hz
    rw [(eq z hz i).2,(eq z hz j).2,← mul_sub,s z]

end OrderFour.Ternary
