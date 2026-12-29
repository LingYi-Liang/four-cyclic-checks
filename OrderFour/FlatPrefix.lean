import OrderFour.Diagram
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

theorem same_from_digits [NeZero p] (π : ZMod N →+* ZMod (p^a)) {i : ℕ}
    (bound : i ≤ a) (same : prefixOf (seq (π x)) i=prefixOf (seq (π z)) i) : Same p i x z := by
  have aux (r : ZMod N) : r.val ≡ (π r).val [MOD p^a] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      rw [ZMod.natCast_zmod_val,← map_natCast π,ZMod.natCast_zmod_val])
  have dv := pow_dvd_pow p bound
  have t : z.val ≡ x.val [MOD p^i] :=
    ((aux z).of_dvd dv).trans ((seq_mod _ _ _ same).symm.trans ((aux x).of_dvd dv).symm)
  obtain ⟨k,hk⟩ := t.dvd
  have h := congrArg (fun u : ℤ => (u:ZMod N)) hk
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val,Nat.cast_pow] at h
  exact ⟨_,h⟩

theorem horiz_cancel (eq : N=4*M) (odd : Odd M)
    (dv : (↑M : ZMod N) ∣ x) : horiz M x=0 := by
  obtain ⟨w,rfl⟩ := dv
  have k := odd_kills eq odd w
  simp only [horiz,nsmul_eq_mul] at k ⊢
  rw [mul_sub] at k
  rw [mul_left_comm (↑(M^2:ℕ) : ZMod N)]
  exact k

theorem on_label (eq : N=4*M) (odd : Odd M) (e : Bool)
    (dv : (↑M : ZMod N) ∣ (x-z)*(y-w)) :
    twisted (shearPhase e) x y * twisted (shearPhase e) z w =
    twisted (shearPhase e) x w * twisted (shearPhase e) z y ↔
    vertical M e x y * vertical M e z w = vertical M e x w * vertical M e z y := by
  have add : horiz M x * y + horiz M z * w = horiz M x * w + horiz M z * y := by
    rw [← sub_eq_zero]
    refine Eq.trans ?_ (horiz_cancel eq odd dv)
    simp only [horiz,nsmul_eq_mul]
    ring
  have nz (d : ZMod N) : ZMod.stdAddChar d ≠ 0 := by
    intro zero
    have h := character_unit d
    rw [zero,zero_mul] at h
    exact zero_ne_one h
  simp only [decompose eq odd,cast_sign eq odd]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (vertical M e x w),← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul,add,mul_left_inj' (nz _)]

theorem rank_iff (eq : N=4*M) (odd : Odd M) (e : Bool)
    (ann : ∀ x ∈ R, ∀ z ∈ R, ∀ y ∈ T, ∀ w ∈ T, (↑M : ZMod N) ∣ (x-z)*(y-w)) :
    RankOne (twisted (shearPhase e)) R T ↔ RankOne (vertical M e) R T :=
  ⟨fun t x hx z hz y hy w hw => (on_label eq odd e (ann x hx z hz y hy w hw)).mp
      (t _ hx _ hz _ hy _ hw),
    fun t x hx z hz y hy w hw => (on_label eq odd e (ann x hx z hz y hy w hw)).mpr
      (t _ hx _ hz _ hy _ hw)⟩

end OrderFour.Advance
