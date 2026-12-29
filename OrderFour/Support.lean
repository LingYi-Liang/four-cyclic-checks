import OrderFour.Diagram
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Changes
variable {V U S : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

theorem transpose_shear (e : Bool) :
    (fun x y : ZMod N => twisted (shearPhase e) y x)=twisted (shearPhase e) := by
  funext x y
  unfold twisted shearPhase
  rw [mul_comm y,mul_comm (lowBit y)]

variable (sp : Spectral A B) (eq : N=4*M) (odd : Odd M)
    (s : Saturated A B (twisted (shearPhase e)) R T) (sub : R ⊆ D) (inA : D ⊆ A)
    (ann : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ T, ∀ w ∈ T, (↑M:ZMod N) ∣ (x-z)*(y-w))
include sp eq odd s sub inA ann

theorem shape (two : B.card%4=2) : R.card%2=1 ∨ R=D := by
  by_cases o : R.card%2=1
  · exact Or.inl o
  right
  have left : 2 ∣ R.card := by omega
  have right : ¬2 ∣ T.card := by
    intro r
    have dv : 4 ∣ R.card*T.card := Nat.mul_dvd_mul left r
    rw [s.size] at dv
    omega
  have rev := s.reverse (Pairing.signed sp eq e)
  rw [transpose_shear] at rev
  apply Subset.antisymm sub
  intro z hz
  obtain ⟨x,hx⟩ := s.nr
  by_contra no
  have val := rev.outside (deformed sp.symm eq e) hx (inA hz) no
  apply right
  apply sign_even _ val
  apply sign_on_prefix eq odd e s.nt
  intro y hy w hw
  rw [mul_comm (y-w)]
  exact ann _ hz _ (sub hx) _ hy _ hw

theorem same_class (hx : x ∈ R) (hz : z ∈ D) (same : colour eq z=colour eq x) : z ∈ R := by
  by_contra no
  have fl := Pairing.signed sp eq e
  have van := (s.reverse fl).outside fl.col hx (inA hz) no
  have rk : RankOne (twisted (shearPhase e)) T {z,x} := by
    apply constant_colour eq odd
    · intro y hy w hw
      simp only [mem_insert,mem_singleton] at hy hw
      rcases hy with rfl|rfl <;> rcases hw with rfl|rfl <;> first | rfl | exact same | exact same.symm
    intro y hy w hw u hu v hv
    have both : ({z,x} : Finset (ZMod N)) ⊆ D := insert_subset_iff.mpr
      ⟨hz,singleton_subset_iff.mpr (sub hx)⟩
    rw [mul_comm (y-w)]
    exact ann _ (both hu) _ (both hv) _ hy _ hw
  obtain ⟨y,hy⟩ := s.nt
  rw [← transpose_shear] at rk
  have v : corr (fun u x => twisted (shearPhase e) x u) T z x =
      ∑ _w ∈ T, twisted (shearPhase e) z y * star (twisted (shearPhase e) x y) :=
    sum_congr rfl fun _ hw => proportional fl.col rk hw hy (by simp) (by simp)
  rw [v,sum_const,nsmul_eq_mul] at van
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr s.nt).ne')
    (mul_ne_zero (fl.row.ne _ _) (star_ne_zero.mpr (fl.row.ne _ _))) van

theorem proper_colours (proper : R ≠ D) :
    ∃ a b : ZMod 4, ∀ z ∈ R, colour eq z=a ∨ colour eq z=b := by
  have diff : ∃ y ∈ T, ∃ w ∈ T, colour eq y≠colour eq w := by
    by_contra! same
    have rank := constant_colour eq odd e same ann
    have b := bound (deformed sp eq e) inA s.cols rank
    rw [← s.size] at b
    exact proper (eq_of_subset_of_card_le sub (Nat.le_of_mul_le_mul_right b (card_pos.mpr s.nt)))
  obtain ⟨y,hy,w,hw,ne⟩ := diff
  obtain ⟨x,hx⟩ := s.nr
  by_cases varies : ∃ z ∈ R, colour eq x ≠ colour eq z
  case neg =>
    push Not at varies
    exact ⟨colour eq x,colour eq x,fun z hz => Or.inl ((varies z hz).symm)⟩
  obtain ⟨z,hz,d⟩ := varies
  have rev := s.rank.reverse
  rw [transpose_shear] at rev
  refine ⟨colour eq x,colour eq z,fun u hu => ?_⟩
  by_cases h : colour eq x=colour eq u
  · exact Or.inl h.symm
  exact Or.inr (two_colours _ _ _ _ _ ne d h (rev.compatible eq hy hw hx hz)
    (rev.compatible eq hy hw hx hu) (rev.compatible eq hy hw hz hu)).symm

omit sp eq odd s sub inA ann [NeZero N] in
theorem rectangle_divisor {ι : Type*} {P Q : ι → Finset (ZMod N)} {i : ι}
    (depth : Depths p q a b P Q) (cop : Nat.Coprime p q) (size : M=p^a*q^b)
    (rp : Same p (depth.l i) x z) (rq : Same q (depth.r i) x z)
    (hy : y ∈ Q i) (hw : w ∈ Q i) : (↑M : ZMod N) ∣ (x-z)*(y-w) := by
  rw [size,Nat.cast_mul]
  apply ((cop.pow _ _).cast (R:=ZMod N)).mul_dvd
  · rw [Nat.cast_pow]
    exact rp.product (depth.cp _ _ hy _ hw) (by omega)
  · rw [Nat.cast_pow]
    exact rq.product (depth.cq _ _ hy _ hw) (by omega)

end OrderFour.Advance
