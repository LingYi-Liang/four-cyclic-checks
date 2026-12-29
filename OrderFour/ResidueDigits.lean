import OrderFour.ResidueTrees
import OrderFour.HiddenRows
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}


/-- Unshifted prefix and one next digit, represented by natural residues. -/
def atNode (p a h : ℕ) (x : ZMod N) := x.val ≡ h [MOD p^a]

def letter (p a : ℕ) [NeZero p] (x : ZMod N) : Fin p :=
  ⟨x.val/p^a%p,Nat.mod_lt _ (NeZero.pos p)⟩

def child (p a h : ℕ) (i : Fin p) := h%p^a+p^a*i.val

omit [NeZero N] in
theorem atNode.before (g : atNode p a h x) (le : r≤a) :
    atNode p r h x := Nat.ModEq.of_dvd (pow_dvd_pow _ le) g

omit [NeZero N] in
theorem atNode.same (g : atNode p a h x) (u : atNode p a h z) :
    atNode p a z.val x := Nat.ModEq.trans g (Nat.ModEq.symm u)

omit [NeZero N] in
theorem atNode.weaken (g : atNode p a h x) (le : r≤a) (u : h ≡ k [MOD p^r]) :
    atNode p r k x := Nat.ModEq.trans (g.before le) u

theorem child_before (p a h) (i : Fin p) : child p a h i ≡ h [MOD p^a] := by
  unfold child Nat.ModEq
  rw [Nat.add_mul_mod_self_left,Nat.mod_mod]

theorem child_zero [NeZero p] (a) : child p a 0 0 = 0 := by simp [child]

omit [NeZero N] in
theorem at_child [NeZero p] (i : Fin p) :
    atNode p (a+1) (child p a h i) x ↔ atNode p a h x ∧ letter p a x=i := by
  have pos : 0<p^a := pow_pos (NeZero.pos _) _
  have small : child p a h i < p^a*p := by
    calc
      _ < p^a+p^a*i.val := Nat.add_lt_add_right (Nat.mod_lt _ pos) _
      _ = p^a*(i.val+1) := by ring
      _ ≤ p^a*p := Nat.mul_le_mul_left _ i.isLt
  constructor
  · intro g
    have hn := g.weaken (Nat.le_succ a) (child_before _ _ _ i)
    unfold atNode Nat.ModEq at g
    rw [pow_succ,Nat.mod_eq_of_lt small] at g
    refine ⟨hn,Fin.ext ?_⟩
    change x.val/p^a%p=_
    rw [← Nat.mod_mul_right_div_self,g,child,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ pos),zero_add]
  rintro ⟨g,e⟩
  unfold atNode Nat.ModEq at g ⊢
  rw [pow_succ,Nat.mod_eq_of_lt small,Nat.mod_mul,child,g]
  rw [show x.val/p^a%p=i.val from congrArg Fin.val e]

omit [NeZero N] in
theorem same_letter [NeZero p] :
    atNode p (a+1) z.val x ↔ atNode p a z.val x ∧ letter p a x=letter p a z := by
  have m := (at_child (x:=z) (a:=a) (h:=z.val) (letter p a z)).mpr ⟨Nat.ModEq.refl _,rfl⟩
  exact (show atNode p (a+1) z.val x ↔ atNode p (a+1) (child p a z.val (letter p a z)) x from
    ⟨fun h => Nat.ModEq.trans h m,fun h => Nat.ModEq.trans h (Nat.ModEq.symm m)⟩).trans (at_child _)

theorem node_iff (dv : p^a ∣ N) : atNode p a z.val x ↔ Same p a x z := by
  constructor
  · intro t
    obtain ⟨m,h⟩ := (Nat.ModEq.symm t).dvd
    have g := congrArg (fun u : ℤ => (u:ZMod N)) h
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val,Nat.cast_pow] at g
    exact ⟨m,g⟩
  rintro ⟨u,hu⟩
  let f := ZMod.castHom dv (ZMod (p^a))
  have t := congrArg f hu
  rw [map_sub,map_mul,map_pow,map_natCast,← Nat.cast_pow,ZMod.natCast_self,
    zero_mul,sub_eq_zero] at t
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← map_natCast f,← map_natCast f,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,t]

theorem digit_eq [NeZero p] (π : ZMod N →+* ZMod (p^a)) (lt : r<a) :
    digitsOf π x r=letter p r x := by
  have e : (π x).val ≡ x.val [MOD p^a] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    rw [ZMod.natCast_zmod_val,← map_natCast π,ZMod.natCast_zmod_val])
  have u := e.of_dvd (pow_dvd_pow p lt)
  apply Fin.ext
  change (π x).val/p^r%p=x.val/p^r%p
  unfold Nat.ModEq at u
  rw [pow_succ] at u
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self _ _ _,u]

end OrderFour.Ternary
