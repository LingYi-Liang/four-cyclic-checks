import OrderFour.BoundaryMove
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable {ι : Type} [Fintype ι] {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N}
variable {i k : ι} {d n : ℕ} [NeZero n]

/-- The order of the horizontal row difference fixes the full
column label in the two-axis table. -/
def fullAt (D : Finset (ZMod N)) (P : ι → Finset (ZMod N)) (f : ι → ZMod N)
    (L : ZMod n) := ∃ i, P i=D ∧ ((f i).val : ZMod n)=L

def whole (D : Finset (ZMod N)) (P : ι → Finset (ZMod N)) (f : ι → ZMod N)
    (L : ZMod n) : ℤ := if fullAt D P f L then 1 else 0

omit [NeZero n] [Fintype ι] in
theorem colour_mod_two (M : ℕ) (e : Bool) (x y : ZMod N) :
    ((colourSign M e x y:ℤ):ZMod 2)=1 := by
  unfold colourSign
  split
  · simp
  · rw [Int.cast_neg,Int.cast_one];decide

omit [NeZero n] [Fintype ι] in
theorem weight_mod_two (M : ℕ) (e : Bool) (P Q : ι → Finset (ZMod N)) (f : ι → ZMod N)
    (x z : ZMod N) (i : ι) :
    (Rect.weight M e P Q f x z i : ZMod 2) =
      if x ∈ P i ∧ z ∈ P i then ((Q i).card:ZMod 2) else 0 := by
  simp only [Rect.weight,Int.cast_ite,Int.cast_mul,Int.cast_natCast,colour_mod_two,
    mul_one,Int.cast_zero]

omit [NeZero N] [NeZero n] [Fintype ι] in
theorem width_even {F : ZMod N → ZMod N → ℂ} (two : B.card%4=2)
    (sat : Saturated A B F R T) (odd : R.card%2=1) : (T.card:ZMod 2)=0 := by
  have e := sat.size
  have ht : 2 ∣ T.card := by
    have m : 2 ∣ R.card*T.card := by omega
    exact Nat.Prime.dvd_mul Nat.prime_two |>.mp m |>.resolve_left (by omega)
  exact (ZMod.natCast_eq_zero_iff _ _).mpr ht

omit [NeZero N] [NeZero n] [Fintype ι] in
theorem width_odd {F : ZMod N → ZMod N → ℂ} (two : B.card%4=2)
    (sat : Saturated A B F R T) (even : 2 ∣ R.card) : (T.card:ZMod 2)=1 := by
  have n : ¬ 2 ∣ T.card := by
    intro h
    have d : 4 ∣ R.card*T.card := Nat.mul_dvd_mul even h
    rw [sat.size] at d
    omega
  rw [← Nat.cast_one (R:=ZMod 2),ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq;omega

omit [NeZero n] in
theorem compression (two : B.card%4=2) (even : 2 ∣ D.card)
    (s : Partition A B (twisted (shearPhase e)) P Q)
    (hx : x ∈ D) (hz : z ∈ D)
    (shape : ∀ i, x ∈ P i → z ∈ P i → (P i).card%2=1 ∨ P i=D)
    (unique : ∀ i, P i=D → ∀ k, P k=D → ((f i).val:ZMod n)=(f k).val → i=k)
    (L : ZMod n) (M : ℕ) :
    (groupWeight (Rect.weight M e P Q f x z) (fun i => (f i).val) L : ZMod 2) =
      (whole D P f L : ZMod 2) := by
  have vanish (i) (neq : P i≠D) : (Rect.weight M e P Q f x z i:ZMod 2)=0 := by
    rw [weight_mod_two]
    split
    next h => exact width_even two (s.sat i) ((shape i h.1 h.2).resolve_right neq)
    next => rfl
  rw [groupWeight,Int.cast_sum,whole]
  split
  next occ =>
    obtain ⟨i,he,mem⟩ := occ
    have m : i ∈ univ.filter (fun k => ((f k).val:ZMod n)=L) := mem_filter.mpr ⟨mem_univ _,mem⟩
    rw [sum_eq_single_of_mem i m]
    · rw [weight_mod_two,he,if_pos ⟨hx,hz⟩,Int.cast_one]
      exact width_odd two (s.sat i) (by rw [he];exact even)
    intro k hk ne
    exact vanish k (fun g => ne (unique k g i he ((mem_filter.mp hk).2.trans mem.symm)))
  next no =>
    rw [Int.cast_zero]
    exact sum_eq_zero (fun i hi => vanish i (fun e => no ⟨i,e,(mem_filter.mp hi).2⟩))

end OrderFour.Advance
