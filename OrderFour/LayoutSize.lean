import OrderFour.TernaryObstruction
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}

variable [NeZero q] {u v c d : ℕ}
variable (g : Layout q a b u v c d eq A B D)

omit [NeZero N] [NeZero q] in
theorem population_one (eq : N=4*M) (D : Finset (ZMod N)) :
    (D.card:ℤ)=∑ k, population eq D (0:ZMod 1) k := by
  let f := fun x => (⟨(colour eq x).val,(colour eq x).val_lt⟩:Fin 4)
  have t := card_eq_sum_card_fiberwise (s:=D) (t:=univ) (f:=f) fun _ _ => mem_univ _
  rw [t,Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold population
  congr 2
  ext x
  rw [mem_filter,mem_filter,and_iff_right (Subsingleton.elim (x.val:ZMod 1) 0)]
  exact and_congr_right (fun _ => Fin.ext_iff)

omit [NeZero N] [NeZero q] in
theorem parity_product {n m : ℕ} (even : 2 ∣ n) (h : n*m%4=2) :
    n%4=2 ∧ m%2=1 := by
  rw [Nat.mul_mod] at h
  have a : n%4=2 := by
    by_contra k
    rw [show n%4=0 by omega,zero_mul] at h
    contradiction
  rw [a] at h
  exact ⟨a,by omega⟩

include g

theorem Layout.size_ternary {m l : ℤ}
    (counts : six eq D q u v 0=⟨m+l,m,m,l,l,l⟩) : (D.card:ℤ)=3*m+4*l := by
  rw [population_one eq,g.tally,counts]
  simp only [Fin.sum_univ_three,Fin.sum_univ_four,cellCounts]
  norm_num
  ring

theorem Layout.impossible {m l : ℤ} (pd : 0<m) (pl : 0<l)
    (counts : six eq D q u v 0=⟨m+l,m,m,l,l,l⟩) (two : B.card%4=2) (even : 2 ∣ D.card) : False := by
  have z := (g.sat 0).size
  rw [← z] at two
  obtain ⟨a,b⟩ := parity_product even two
  have sz := g.size_ternary counts
  exact g.exclude pd pl (by omega) (by unfold Layout.width;omega) counts

end OrderFour.Ternary
