import OrderFour.ZeroBlocks
set_option autoImplicit false
noncomputable section
namespace OrderFour.Direct
open Finset Rect Filtering
open scoped Classical
variable {N M : ℕ} [NeZero N]
variable {A B D R W T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ} {e : Bool}
open Reduction Matrix
variable {f : ↥A → ↥B → Bool} (σ : ↥A ≃ ↥B)

/-- The mask identity follows from the signed counts of actual
rectangles in each orientation. No projection or commutation
identities are assumed. -/
theorem Cover.readout (eq : N=4*M) (sp : Spectral A B) (even : 2 ∣ A.card)
    (c : Cover A B e f) (d : Cover B A e (rev f)) :
    red A (cut σ e f) =
      red A (raw σ false)*red A (colBit σ bit)*red A (backward σ false)*
        red A (indicator (fun i : ↥A => Selections.highBit i.val))*red A (raw σ false) := by
  have blocks := commute_transfer (forward_gram σ sp eq e) (orthogonal σ sp eq e)
    (cancel_count sp.1) (comm _ _ (col_zeros σ eq sp c)) (comm _ _ (row_zeros σ eq sp c d))
  have h := congrArg (red A) blocks
  simp only [map_mul] at h
  have total := congrArg (red A) (cut_sum σ e f)
  rw [map_add] at total
  have read := high_read (reduced_orthogonal σ sp eq even e)
    (low_commute σ eq sp e) h (d.dual σ eq sp) (c.forward σ eq sp) total
  cases e
  · exact read
  · simpa only [red_raw,red_back] using read

theorem same_type {g : ↥A → ↥B → Bool} (eq : N=4*M) (sp : Spectral A B)
    (even : 2 ∣ A.card) (c : Cover A B false f) (d : Cover B A false (rev f))
    (c' : Cover A B true g) (d' : Cover B A true (rev g)) : f=g := by
  let σ : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa using sp.2.1)
  have same := (c.readout σ eq sp even d).trans (c'.readout σ eq sp even d').symm
  funext i w
  obtain ⟨j,rfl⟩ := σ.surjective w
  have h := congrArg (fun X : Bar A => X i j) same
  change red A (cut σ false f) i j = red A (cut σ true g) i j at h
  rw [red_cut,red_cut] at h
  have nz := entry_ne false i.val (σ j).val
  by_cases e : f i (σ j) = true
  · rw [if_pos e] at h
    split at h
    next v => rw [e,v]
    next => exact (nz h).elim
  · rw [if_neg e] at h
    split at h
    next => exact (nz h.symm).elim
    next n => exact Bool.eq_iff_iff.mpr (iff_of_false e n)

end OrderFour.Direct
