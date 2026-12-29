import OrderFour.EqualSupports
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Changes
variable {V U S : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

/-- Opposite relative phases cannot be supplied by odd roots when
the binary signs agree. -/
theorem not_opposite (eq : N=4*M) (odd : Odd M)
    (same : colourSign M e x y*colourSign M e z y=colourSign M e x w*colourSign M e z w) :
    twisted (shearPhase e) x y*star (twisted (shearPhase e) z y) ≠
      -(twisted (shearPhase e) x w*star (twisted (shearPhase e) z w)) := by
  rw [ratio eq odd,ratio eq odd,same,← mul_neg]
  have nz (x y : ZMod N) : colourSign M e x y ≠ 0 := by
    unfold colourSign; split <;> norm_num
  have notzero : ((colourSign M e x w*colourSign M e z w:ℤ):ℂ)≠0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero (nz x w) (nz z w))
  intro h
  have g := congrArg (fun z : ℂ => z^M) (mul_left_cancel₀ notzero h)
  have root : ZMod.stdAddChar (horiz M (x-z))^M = 1 := by
    rw [← AddChar.map_nsmul_eq_pow,odd_kills eq odd,AddChar.map_zero_eq_one]
  change (ZMod.stdAddChar (horiz M (x-z))^y.val)^M =
    (-ZMod.stdAddChar (horiz M (x-z))^w.val)^M at g
  rw [odd.neg_pow,pow_right_comm _ y.val,pow_right_comm _ w.val,root,one_pow,one_pow] at g
  norm_num at g

theorem strict_half (eq : N=4*M) (odd : Odd M) (sp : Spectral A B)
    (a : Saturated A B (twisted (shearPhase e)) R V)
    (b : Saturated A B (twisted (shearPhase e)) R W) (dj : Disjoint V W)
    (sub : S ⊆ R) (rank : RankOne (twisted (shearPhase e)) S (V ∪ W))
    (signs : RankOne (vertical M e) R (V ∪ W)) :
    2*S.card<R.card := by
  have pair := Pairing.signed sp eq e
  have cov := union_subset a.cols b.cols
  have size := bound pair.row (sub.trans a.rows) cov rank
  have same := Nat.mul_left_cancel (card_pos.mpr a.nr) (a.size.trans b.size.symm)
  have area : (V ∪ W).card=2*W.card := by rw [card_union_of_disjoint dj,same,two_mul]
  have arith : 2*S.card≤R.card := by
    rw [area,← mul_assoc,mul_comm S.card,← b.size] at size
    exact Nat.le_of_mul_le_mul_right size (card_pos.mpr b.nt)
  refine lt_of_le_of_ne arith fun equal => ?_
  have pos := card_pos.mpr a.nr
  have sn : S.Nonempty := card_pos.mp (by omega)
  have dn : (R \ S).Nonempty := by rw [← card_pos,card_sdiff_of_subset sub];omega
  have sat : Saturated A B (twisted (shearPhase e)) S (V ∪ W) := by
    refine ⟨sub.trans a.rows,cov,sn,a.nt.mono subset_union_left,rank,?_⟩
    rw [area,← mul_assoc,mul_comm S.card,equal,b.size]
  obtain ⟨x,hx⟩ := sn
  obtain ⟨z,hz⟩ := dn
  obtain ⟨y,hy⟩ := a.nt
  obtain ⟨w,hw⟩ := b.nt
  have sig := signs x (sub hx) z (mem_sdiff.mp hz).1 y (mem_union_left _ hy) w (mem_union_right _ hw)
  exact not_opposite eq odd ((vertical_cross eq odd _ _ _ _ _).mp sig)
    (half_opposite pair sat sub rfl dj a b hx hz hy hw)

end OrderFour.Advance
