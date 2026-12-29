import OrderFour.FibreCounts
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast
variable [NeZero p]

/-- Only the equality classes of the linear phases matter. No
ordering of the characters in the prime cycle is used. -/
theorem prime_samples (hp : p.Prime) (dv : p ∣ N)
    (f : ZMod N → ZMod N) (d : ZMod N → Fin p) (w : ZMod N → ℤ)
    (cycle : ∀ x ∈ D, p • f x=0)
    (agree : ∀ x ∈ D, ∀ z ∈ D, f x=f z ↔ d x=d z)
    (zero : ∑ x ∈ D, (w x:ℂ)*ZMod.stdAddChar (f x)=0) : EqualCounts D d w := by
  let h := (↑(N/p) : ZMod N)
  have ord : addOrderOf h=p := Small.step_order hp dv
  have ex (x) : ∃ k : ℕ, x ∈ D → f x=k • h := by
    by_cases hx : x ∈ D
    · obtain ⟨k,r⟩ := killed_multiple dv (cycle _ hx)
      exact ⟨k,fun _ => r⟩
    exact ⟨0,fun m => (hx m).elim⟩
  choose k hk using ex
  let key := fun x => (k x:ZMod p)
  have rel (x) (hx : x ∈ D) (z) (hz : z ∈ D) : key x=key z ↔ d x=d z := by
    rw [← agree x hx z hz,hk x hx,hk z hz,nsmul_eq_nsmul_iff_modEq,ord]
    exact ZMod.natCast_eq_natCast_iff _ _ _
  have vanish : ∑ x : ↥D, (w x.val:ℂ)*ZMod.stdAddChar h^(k x.val)=0 := by
    rw [← sum_coe_sort D] at zero
    refine Eq.trans (sum_congr rfl fun i _ => ?_) zero
    rw [hk i.val i.property,AddChar.map_nsmul_eq_pow]
  have pr := primitiveChar h
  rw [ord] at pr
  let g : ZMod p → ℤ := groupWeight (fun x : ↥D => w x.val) (fun x => k x.val)
  have val (u : ZMod p) : (∑ x ∈ D with key x=u, w x)=g u := by
    rw [sum_filter,← sum_coe_sort D]
    unfold g groupWeight
    rw [sum_filter]
  apply count_transport D key d w rel
  intro u v
  rw [val,val]
  exact prime_equal hp g (weighted _ _ pr vanish) _ _

omit [NeZero p] in
theorem signed_samples (eq : N=4*M) (odd : Odd M)
    (x : ZMod N) (zero : corr (twisted (shearPhase e)) R y w = 0) :
    ∑ z ∈ R, ((colourSign M e z y*colourSign M e z w:ℤ):ℂ)*
      ZMod.stdAddChar ((z-x)*(horiz M (y-w))) = 0 := by
  have symm (i j : ZMod N) : colourSign M e i j=colourSign M e j i := by
    have h : vertical M e i j=vertical M e j i := by
      unfold vertical shearPhase
      rw [mul_comm i j,mul_comm (lowBit i)]
    unfold colourSign
    split_ifs <;> first | rfl | grind
  have trans (u v : ZMod N) : twisted (shearPhase e) u v=twisted (shearPhase e) v u :=
    congrFun (congrFun (transpose_shear e) v) u
  rw [← zero_mul (ZMod.stdAddChar (-(x*horiz M (y-w)))),← zero,corr,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [trans z y,trans z w,ratio eq odd,symm z y,symm z w,
    ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,
    mul_assoc,← AddChar.map_add_eq_mul,sub_mul,sub_eq_add_neg]

end OrderFour.Advance
