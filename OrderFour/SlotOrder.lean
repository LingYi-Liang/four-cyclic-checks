import OrderFour.ResidueDigits
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}


variable [NeZero p] [NeZero q]

def Differ (p r : ℕ) [NeZero p] (x z : ZMod N) :=
  atNode p r z.val x ∧ letter p r x≠letter p r z

omit [NeZero q] [NeZero N] in
theorem child_differ {i j : Fin p} (m : atNode p (r+1) (child p r h i) x)
    (n : atNode p (r+1) (child p r h j) z) (ne : i≠j) : Differ p r x z := by
  obtain ⟨u,a⟩ := (at_child i).mp m
  obtain ⟨v,b⟩ := (at_child j).mp n
  exact ⟨u.same v,by rw [a,b];exact ne⟩

omit [NeZero q] [NeZero N] in
theorem Differ.ne (h : Differ p r x z) : x≠z := by rintro rfl;exact h.2 rfl

omit [NeZero q] [NeZero N] in
theorem deep_or_split (le : r≤a) (same : atNode p r z.val x) :
    atNode p a z.val x ∨ ∃ k, r≤k ∧ k<a ∧ Differ p k x z := by
  induction a,le using Nat.le_induction with
  | base => exact Or.inl same
  | succ n h ih =>
    rcases ih with m|⟨s,u,v,k⟩
    · by_cases eq : letter p n x=letter p n z
      · exact Or.inl (same_letter.mpr ⟨m,eq⟩)
      exact Or.inr ⟨n,h,Nat.lt_succ_self _,m,eq⟩
    exact Or.inr ⟨s,u,by omega,k⟩

theorem diff_order (hp : p.Prime) (hq : q.Prime) (cop : Nat.Coprime p q)
    (size : N=4*(p^a*q^b)) (lt : r<a) (gt : s<b)
    (m : Differ p r x z) (n : Differ q s x z) :
    period (x-z)=p^(a-r)*q^(b-s) := by
  let j : Fin a := (⟨r,lt⟩:Fin a).rev
  let k : Fin b := (⟨s,gt⟩:Fin b).rev
  have dv : p^a ∣ N := by rw [size];exact dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _
  have dw : q^b ∣ N := by rw [size];exact dvd_mul_of_dvd_right (Nat.dvd_mul_left _ _) _
  let π := ZMod.castHom dv (ZMod (p^a))
  let ρ := ZMod.castHom dw (ZMod (q^b))
  rw [show a-r=j.val+1 by simp only [j,Fin.val_rev];omega,
    show b-s=k.val+1 by simp only [k,Fin.val_rev];omega]
  apply two_orders (π:=π) (ρ:=ρ) hp hq cop size
  · simp only [j,Fin.rev_rev];exact (node_iff ((pow_dvd_pow p lt.le).trans dv)).mp m.1
  · simp only [k,Fin.rev_rev];exact (node_iff ((pow_dvd_pow q gt.le).trans dw)).mp n.1
  · simp only [j,Fin.rev_rev,digit_eq π lt];exact m.2
  · simp only [k,Fin.rev_rev,digit_eq ρ gt];exact n.2

omit [NeZero q] in
theorem last_order (hp : p.Prime) (cop : Nat.Coprime p q)
    (size : N=4*(p^a*q^b)) (lt : r<a)
    (m : Differ p r x z) (n : atNode q b z.val x) :
    period (x-z)=p^(a-r) := by
  let j : Fin a := (⟨r,lt⟩:Fin a).rev
  have dv : p^a ∣ N := by rw [size];exact dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _
  have dw : q^b ∣ N := by rw [size];exact dvd_mul_of_dvd_right (Nat.dvd_mul_left _ _) _
  let π := ZMod.castHom dv (ZMod (p^a))
  rw [show a-r=j.val+1 by simp only [j,Fin.val_rev];omega]
  apply single_order π j hp cop size _ ((node_iff dw).mp n)
  · simp only [j,Fin.rev_rev,digit_eq π lt];exact m.2
  · simp only [j,Fin.rev_rev];exact (node_iff ((pow_dvd_pow p lt.le).trans dv)).mp m.1

theorem vague_order (hp : p.Prime) (hq : q.Prime) (cop : Nat.Coprime p q)
    (size : N=4*(p^a*q^b)) (lt : r≤a) (gt : s<b)
    (m : atNode p r z.val x) (n : Differ q s x z) :
    ∃ u, u≤a-r ∧ period (x-z)=p^u*q^(b-s) := by
  rcases deep_or_split lt m with same|⟨k,low,high,d⟩
  · refine ⟨0,Nat.zero_le _,?_⟩
    rw [pow_zero,one_mul]
    exact last_order hq cop.symm (by rw [size,mul_comm (q^b)]) gt n same
  exact ⟨a-k,by omega,diff_order hp hq cop size high gt d n⟩

end OrderFour.Ternary
