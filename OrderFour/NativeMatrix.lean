import OrderFour.OddRing
import OrderFour.Partitions
import OrderFour.Trials

/- The two deformed complex matrices with coefficients in the
odd-denominator subring. The adjoint is taken before reduction. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Reduction
open Matrix Finset
variable {N M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem adj_mem (e : Bool) (x y : ZMod N) : star (twisted (shearPhase e) x y) ∈ coeffs := by
  rw [twisted,star_mul,star_char]
  apply coeffs.mul_mem _ (root_mem _)
  have t : star (shearPhase e (lowBit x) (lowBit y)) =
      shearPhase (!e) (lowBit x) (lowBit y) := by
    unfold shearPhase
    split <;> cases e <;> simp [← starRingEnd_apply,Complex.conj_I]
  rw [t]
  exact phase_mem _ _ _

def adj (e : Bool) (x y : ZMod N) : ↥coeffs := ⟨_,adj_mem e x y⟩

theorem adj_same (x y : ZMod N) : reduce (adj true x y) = reduce (adj false x y) := by
  have h : adj true x y = if Filtering.bit x && Filtering.bit y then
      -adj false x y else adj false x y := by
    apply Subtype.ext
    have hs := Filtering.sign_step x y
    unfold Bridge.sign at hs
    split
    next e =>
      rw [if_pos e] at hs
      change star (twisted _ x y) = -star (twisted _ x y)
      rw [hs,star_neg]
    next e =>
      rw [if_neg e] at hs
      exact congrArg star hs
  rw [h]
  split
  · rw [map_neg,neg]
  · rfl

abbrev Op (A : Finset (ZMod N)) := Matrix A A (↥coeffs)
abbrev Bar (A : Finset (ZMod N)) := Matrix A A Residue

def evalC (A : Finset (ZMod N)) : Op A →+* Matrix A A ℂ := coeffs.subtype.mapMatrix
def red (A : Finset (ZMod N)) : Op A →+* Bar A := reduce.mapMatrix

def raw (σ : ↥A ≃ ↥B) (e : Bool) : Op A := Matrix.of fun i j => entry e i.val (σ j).val
def backward (σ : ↥A ≃ ↥B) (e : Bool) : Op A := Matrix.of fun i j => adj e j.val (σ i).val

theorem red_raw (σ : ↥A ≃ ↥B) : red A (raw σ true) = red A (raw σ false) :=
  Matrix.ext fun _ _ => entry_same _ _

theorem red_back (σ : ↥A ≃ ↥B) : red A (backward σ true) = red A (backward σ false) :=
  Matrix.ext fun _ _ => adj_same _ _

omit [NeZero N] in
theorem red_add (a : Bar A) : a+a=0 := Matrix.ext fun _ _ => char_two _

omit [NeZero N] in
theorem eval_inj (A : Finset (ZMod N)) : Function.Injective (evalC A) := by
  intro x y eq
  apply Matrix.ext
  intro i j
  exact Subtype.ext (congrArg (fun z => z i j) eq)

theorem orthogonal (σ : ↥A ≃ ↥B) (sp : Spectral A B) (eq : N=4*M) (e : Bool) :
    backward σ e * raw σ e = (A.card:Op A) := by
  apply eval_inj
  rw [map_mul,map_natCast]
  ext i j
  rw [Matrix.mul_apply,Matrix.natCast_apply]
  have h := (Rect.Pairing.signed sp eq e).col.gram (σ j).val (σ j).property
    (σ i).val (σ i).property
  rw [← sum_coe_sort A] at h
  change (∑ k : ↥A, star (twisted (shearPhase e) k.val (σ i).val) *
    twisted (shearPhase e) k.val (σ j).val) = _
  simp_rw [mul_comm (star _)]
  have test : (σ j).val=(σ i).val ↔ i=j := by rw [Subtype.val_inj,σ.injective.eq_iff,eq_comm]
  rw [h]
  by_cases eq0 : i=j
  · rw [if_pos (test.mpr eq0),if_pos eq0]
  · rw [if_neg (mt test.mp eq0),if_neg eq0,Nat.cast_zero]

theorem reduced_orthogonal (σ : ↥A ≃ ↥B) (sp : Spectral A B) (eq : N=4*M)
    (even : 2 ∣ A.card) (e : Bool) :
    red A (backward σ e) * red A (raw σ e) = 0 := by
  rw [← map_mul,orthogonal σ sp eq,map_natCast]
  obtain ⟨k,hk⟩ := even
  have he : (A.card:Bar A) = ((2*k:ℕ):Bar A) := congrArg Nat.cast hk
  rw [he,Nat.cast_mul,Nat.cast_ofNat,two_mul,red_add]

def indicator (d : ↥A → Bool) : Op A := diagonal fun x => if d x then 1 else 0
def lo (A : Finset (ZMod N)) : Op A := indicator (fun x => Filtering.bit x.val)
def hi (A : Finset (ZMod N)) (e : Bool) : Op A := indicator fun x =>
  Selections.highBit x.val ^^ (e && Filtering.bit x.val)

omit [NeZero N] in
theorem red_shear (A : Finset (ZMod N)) : red A (hi A true) = red A (hi A false) + red A (lo A) := by
  ext i j
  by_cases e : i=j
  · subst j
    simp only [red,RingHom.mapMatrix_apply,Matrix.map_apply,hi,lo,indicator,diagonal_apply_eq,
      Matrix.add_apply]
    have table (x y : Bool) : reduce (if x ^^ (true && y) then 1 else 0) =
        reduce (if x ^^ (false && y) then 1 else 0) + reduce (if y then 1 else 0) := by
      cases x <;> cases y <;> simp [char_two]
    exact table _ _
  · simp [red,hi,lo,indicator,e]

end OrderFour.Reduction
