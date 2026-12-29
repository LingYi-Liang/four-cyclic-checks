import OrderFour.MaskMatrix
set_option autoImplicit false
noncomputable section
namespace OrderFour.Direct
open Finset Rect Filtering
open scoped Classical
variable {N M : ℕ} [NeZero N]
variable {A B D R W T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ} {e : Bool}
open Reduction Matrix
variable {f : ↥A → ↥B → Bool} (σ : ↥A ≃ ↥B)

/-- Transpose a reduced matrix on B and use the given enumeration
to read it in the original coordinates. -/
def turn (V : Bar B) : Bar A := reindexRingEquiv Residue σ.symm Vᵀ

omit [NeZero N] in
theorem turn_entry (V : Bar B) (i j : ↥A) : turn σ V i j = V (σ j) (σ i) := rfl

omit [NeZero N] in
theorem turn_mul (X Y : Bar B) : turn σ (X*Y) = turn σ Y * turn σ X := by
  unfold turn;rw [transpose_mul,map_mul]

theorem entry_swap (e : Bool) (x y : ZMod N) : entry e x y = entry e y x := by
  apply Subtype.ext
  change twisted _ x y = twisted _ y x
  unfold twisted shearPhase
  rw [mul_comm x,mul_comm (lowBit x)]

theorem adj_swap (e : Bool) (x y : ZMod N) : adj e x y = adj e y x :=
  Subtype.ext (congrArg star (congrArg coeffs.subtype (entry_swap e x y)))

theorem turn_cut (f : ↥A → ↥B → Bool) (e : Bool) :
    turn σ (red B (cut σ.symm e (rev f))) = red A (cut σ e (other f)) := by
  ext i j
  rw [turn_entry,red_cut,red_cut,Equiv.symm_apply_apply,rev,other,entry_swap]

theorem turn_raw (e : Bool) :
    turn σ (red B (raw σ.symm e)) = red A (raw σ e) := by
  ext i j
  rw [turn_entry]
  change reduce (entry e (σ j).val (σ.symm (σ i)).val) = reduce (entry e i.val (σ j).val)
  rw [Equiv.symm_apply_apply,entry_swap]

theorem turn_back (e : Bool) :
    turn σ (red B (backward σ.symm e)) = red A (backward σ e) := by
  ext i j
  rw [turn_entry]
  change reduce (adj e (σ i).val (σ.symm (σ j)).val) = reduce (adj e j.val (σ i).val)
  rw [Equiv.symm_apply_apply,adj_swap]

omit [NeZero N] in
theorem turn_indicator (d : ↥B → Bool) :
    turn σ (red B (indicator d)) = red A (indicator fun i => d (σ i)) := by
  ext i j
  rw [turn_entry,red_indicator,red_indicator]
  by_cases eq : i=j
  · subst j;rw [diagonal_apply_eq,diagonal_apply_eq]
  · rw [diagonal_apply_ne _ (mt σ.injective.eq_iff.mp (Ne.symm eq)),diagonal_apply_ne _ eq]

theorem Cover.dual (eq : N=4*M) (sp : Spectral A B) (c : Cover B A e (rev f)) :
    red A (cut σ e (other f)) = red A (cut σ e (other f)) *
      red A (colBit σ Selections.highBit) * red A (backward σ e) *
      red A (lo A) * red A (raw σ e) := by
  have h := congrArg (turn σ) (c.forward σ.symm eq sp.symm)
  simp only [turn_mul,turn_raw,turn_cut,turn_back,colBit,turn_indicator,
    Equiv.symm_apply_apply] at h
  simpa only [lo,colBit,Matrix.mul_assoc] using h

end OrderFour.Direct
