import OrderFour.Blocks
import OrderFour.Colours

/- Section 6, from the two runs with common filters to the physical
binary test. The implication is on actual labels in ZMod N. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Filtering
open Rect Bridge Finset
variable {N M k : ℕ} [NeZero N] {A B : Finset (ZMod N)}
variable {x z u v : ZMod N} {live : ZMod N → Finset (ZMod N)}

def bit (x : ZMod N) : Bool := decide (lowBit x = 1)

theorem sign_step (x y : ZMod N) :
    twisted (shearPhase true) x y = sign (bit x) (bit y) (twisted (shearPhase false) x y) := by
  have hx : lowBit x=0 ∨ lowBit x=1 := by unfold lowBit; omega
  have hy : lowBit y=0 ∨ lowBit y=1 := by unfold lowBit; omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [twisted,bit,sign,shearPhase,hx,hy]

theorem restore_step (x y : ZMod N) :
    factor Complex.I (bit x) (bit y) * twisted (shearPhase false) x y =
      ZMod.stdAddChar (x*y) := by
  have hx : lowBit x=0 ∨ lowBit x=1 := by unfold lowBit; omega
  have hy : lowBit y=0 ∨ lowBit y=1 := by unfold lowBit; omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    simp [twisted,bit,factor,shearPhase,hx,hy]
  rw [mul_left_comm,Complex.I_mul_I]
  ring

omit [NeZero N] in
theorem Sparse.cross {F : ZMod N → ZMod N → ℂ} (s : Sparse A B F live)
    (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z) (xu : u ∈ live x)
    (zu : u ∈ live z) (xv : v ∈ live x) (uv : u ≠ v) :
    Cross (F x u) (F x v) (F z u) (F z v) := by
  obtain ⟨w,_,e,_,ortho⟩ := s.follow hx hz ne xu zu
  have vw : v = w := by
    rw [e,mem_insert,mem_singleton] at xv
    exact xv.resolve_left uv.symm
  subst w
  exact crossOfOrthogonal _ _ _ _ _ _ 1 one_ne_zero ortho
    ((mul_comm _ _).trans (s.flat.unit _ _)) ((mul_comm _ _).trans (s.flat.unit _ _))

theorem physical (s : ∀ e, Sparse A B (twisted (shearPhase e)) live)
    (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z) (xu : u ∈ live x)
    (zu : u ∈ live z) (xv : v ∈ live x) (uv : u ≠ v) :
    Cross (ZMod.stdAddChar (x*u)) (ZMod.stdAddChar (x*v))
      (ZMod.stdAddChar (z*u)) (ZMod.stdAddChar (z*v)) := by
  have f := (s false).cross hx hz ne xu zu xv uv
  have g := (s true).cross hx hz ne xu zu xv uv
  simp only [sign_step] at g
  have same := lowOrColumn _ _ _ _ ((s false).flat.ne x v) ((s false).flat.ne z u) f g
  simpa only [restore_step] using restore Complex.I _ _ _ _ f same

theorem cross_product (eq : N=4*M)
    (f : Cross (ZMod.stdAddChar (x*u)) (ZMod.stdAddChar (x*v))
      (ZMod.stdAddChar (z*u)) (ZMod.stdAddChar (z*v))) :
    (x-z)*(u-v) = ((2*M : ℕ):ZMod N) := by
  have ne : M ≠ 0 := fun m => NeZero.ne N (by rw [eq,m,mul_zero])
  have n1 : (1:ℕ) < N := by omega
  have h : ZMod.stdAddChar ((2*M : ℕ):ZMod N) = -1 := by
    have g := half_phase eq (1:ZMod N)
    have t : (1:ZMod N).val = 1 := by
      simpa only [Nat.cast_one] using ZMod.val_cast_of_lt n1
    rwa [nsmul_one,t,pow_one] at g
  unfold Cross at f
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,
      ← neg_one_mul (ZMod.stdAddChar _),← h,← AddChar.map_add_eq_mul] at f
  have e := ZMod.injective_stdAddChar f
  rw [show (x-z)*(u-v)= (x*u+z*v) - (x*v+z*u) by ring,e,add_sub_cancel_right]

theorem retained (eq : N=4*M) (odd : Odd M) (sp : Spectral A B) (pos : 0<k)
    (size : A.card=2*k) (sub : ∀ x ∈ A, live x ⊆ B)
    (runs : ∀ e, Run A B (twisted (shearPhase e)) (start A B) (finish A live k))
    (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z) (xu : u ∈ live x) (zu : u ∈ live z) :
    ∃ v, u ≠ v ∧ live x={u,v} ∧ live z={u,v} ∧
      (colour eq x-colour eq z)*(colour eq u-colour eq v)=2 ∧
      (M:ZMod N) ∣ (x-z)*(u-v) := by
  have s := fun e => (runs e).sparse (Pairing.signed sp eq e) pos size sub
  obtain ⟨v,uv,ex,ez,_⟩ := (s false).follow hx hz ne xu zu
  have h := cross_product eq (physical s hx hz ne xu zu
    (show v ∈ live x by rw [ex];simp) uv)
  refine ⟨v,uv,ex,ez,?_,?_⟩
  · rw [← map_sub,← map_sub,← map_mul,h,map_natCast]
    obtain ⟨r,hr⟩ := odd
    rw [hr]
    push_cast
    have c : (4:ZMod 4) = 0 := by decide
    calc
      _ = 4*(r:ZMod 4)+2 := by ring
      _ = _ := by rw [c,zero_mul,zero_add]
  · rw [h,Nat.cast_mul]
    exact dvd_mul_left _ _

end OrderFour.Filtering
