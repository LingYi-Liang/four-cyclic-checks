import OrderFour.Halving
import OrderFour.PrefixPhase

/- Binary colours in a four-primary coordinate. The use of a finite
check below is limited to five individual elements of ZMod 4. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Rect
open Finset
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {x z y w : ZMod N} {A B R T D : Finset (ZMod N)}

def colour (eq : N = 4*M) : ZMod N →+* ZMod 4 :=
  ZMod.castHom (show 4 ∣ N by rw [eq];exact Nat.dvd_mul_right _ _) _

theorem colour_val (eq : N = 4*M) (x : ZMod N) : (colour eq x).val = x.val%4 := by
  rw [show colour eq x = (x.val:ZMod 4) by
    rw [← map_natCast (colour eq),ZMod.natCast_zmod_val],ZMod.val_natCast]

theorem colour_low (eq : N = 4*M) (x : ZMod N) : (colour eq x).val%2 = lowBit x := by
  rw [colour_val,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  rfl

theorem cross_eq (e : Bool) (same : lowBit x = lowBit z ∨ lowBit y = lowBit w) :
    twisted (shearPhase e) x y * twisted (shearPhase e) z w =
    twisted (shearPhase e) x w * twisted (shearPhase e) z y ↔ (x-z)*(y-w)=0 := by
  have phase : shearPhase e (lowBit x) (lowBit y) * shearPhase e (lowBit z) (lowBit w) =
      shearPhase e (lowBit x) (lowBit w) * shearPhase e (lowBit z) (lowBit y) := by
    rcases same with s|s
    · rw [s,mul_comm]
    · rw [s]
  have nz (i j) : shearPhase e i j ≠ 0 := by
    intro z
    have h := phase_unit e i j
    rw [z,zero_mul] at h
    exact zero_ne_one h
  unfold twisted
  rw [mul_mul_mul_comm,mul_mul_mul_comm (ZMod.stdAddChar (x*w)),phase,
    mul_left_inj' (mul_ne_zero (nz _ _) (nz _ _)),← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul,ZMod.injective_stdAddChar.eq_iff,← sub_eq_zero,
    show x*y + z*w - (x*w + z*y) = (x-z)*(y-w) by ring]

def Compatible (x z y w : ZMod 4) : Prop :=
  x.val%2 = z.val%2 ∨ y.val%2 = w.val%2 → (x-z)*(y-w)=0

theorem RankOne.compatible (eq : N=4*M) (h : RankOne (twisted (shearPhase e)) R T)
    (hx : x ∈ R) (hz : z ∈ R) (hy : y ∈ T) (hw : w ∈ T) :
    Compatible (colour eq x) (colour eq z) (colour eq y) (colour eq w) := by
  intro he
  simp only [colour_low] at he
  have t := (cross_eq e he).mp (h _ hx _ hz _ hy _ hw)
  rw [← map_sub,← map_sub,← map_mul,t,map_zero]

set_option maxHeartbeats 800000 in
theorem two_colours (a b r s t : ZMod 4) (ne : a ≠ b) (rs : r ≠ s) (rt : r ≠ t)
    (h : Compatible a b r s) (k : Compatible a b r t) (l : Compatible a b s t) : s = t := by
  revert a b r s t
  unfold Compatible
  decide

theorem constant_colour (eq : N = 4*M) (odd : Odd M) (e : Bool)
    (const : ∀ y ∈ T, ∀ w ∈ T, colour eq y = colour eq w)
    (ann : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ T, ∀ w ∈ T, (M:ZMod N) ∣ (x-z)*(y-w)) :
    RankOne (twisted (shearPhase e)) D T := by
  intro x hx z hz y hy w hw
  have h := const y hy w hw
  have low : lowBit y = lowBit w := by rw [← colour_low eq,h,colour_low eq]
  apply (cross_eq e (Or.inr low)).mpr
  have dz : M • (y-w) = 0 :=
    (cofactor_kernel eq (colour eq) _).mpr (by rw [map_sub,h,sub_self])
  obtain ⟨u,hu⟩ := ann _ hx _ hz _ hy _ hw
  have d4 : (4:ZMod N) * (M:ZMod N) = 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod N) (n:=4),← Nat.cast_mul,← eq,ZMod.natCast_self]
  have zero4 : 4 • ((x-z)*(y-w)) = 0 := by
    rw [hu,nsmul_eq_mul,Nat.cast_ofNat,← mul_assoc,show (4:ZMod N)*M=0 from d4,zero_mul]
  have zeroM : M • ((x-z)*(y-w)) = 0 := by
    rw [nsmul_eq_mul,mul_left_comm,← nsmul_eq_mul,dz,mul_zero]
  have cz : Nat.Coprime 4 M := (Nat.coprime_two_left.mpr odd).pow_left 2
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero4
  have hm := addOrderOf_dvd_iff_nsmul_eq_zero.mpr zeroM
  have ord : addOrderOf ((x-z)*(y-w)) = 1 := Nat.dvd_one.mp
    ((Nat.dvd_gcd hd hm).trans (dvd_of_eq cz.gcd_eq_one))
  have u0 := addOrderOf_nsmul_eq_zero ((x-z)*(y-w))
  rwa [ord,one_smul] at u0

end OrderFour.Rect
