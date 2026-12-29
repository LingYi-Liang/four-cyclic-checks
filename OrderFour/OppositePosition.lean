import OrderFour.OutsideRows
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}


variable (t : Interior M A B D e P Q f π ρ j k)






variable {t}

variable [Fintype ι] {u : Fin p} {s : Fin q} (c : Corners t i u s)




variable {v : Fin p} {w' : Fin q} {g : ManyColours t i}


variable (a0 : OpenCorner g m u v s w')
include a0

theorem OpenCorner.twice : (Q m).card=2*(Q i).card := by
  have e := (t.partition.sat m).size.trans (t.partition.sat i).size.symm
  rw [g.full,a0.half,mul_comm 2,mul_assoc] at e
  exact Nat.mul_left_cancel (card_pos.mpr (t.partition.sat m).nr) e

theorem OpenCorner.none_across (pair : Joint t x z) (same : colour t.eq x=colour t.eq z)
    (hx : x ∈ P m) (hz : z ∈ P m) :
    t.coeff x z (location t i v w')=0 := by
  have n := a0.total pair same
  rw [← a0.key,t.single g.reduced pair.hx pair.left pair.right a0.group hx,
    same_weight t hx hz same,a0.twice] at n
  omega

theorem OpenCorner.other (pair : Joint t x z) (same : colour t.eq x=colour t.eq z)
    (no_same : ∀ n, sameGroup t.dep j k D n → t.key n=t.key m → x ∉ P n) :
    ∃ n, OpenCorner g n v u w' s ∧ x ∈ P n ∧ z ∈ P n := by
  have h := a0.total pair same
  rw [← a0.key] at h
  have zero : t.coeff x z (t.key m)=0 := by
    apply t.absent pair.hx pair.left pair.right
    exact fun _ gk key kx => (no_same _ gk key kx).elim
  rw [zero,zero_add] at h
  have nz : t.coeff x z (location t i v w')≠0 := by
    rw [h];exact mul_ne_zero (by decide) (Int.natCast_ne_zero.mpr (card_pos.mpr (t.partition.sat i).nt).ne')
  obtain ⟨n,gn,on,nx,nz,_⟩ := g.off_value pair a0.far_empty nz
  exact ⟨n,⟨gn,on,fun t => a0.far_empty ((g.present _ _).mpr t),a0.along,a0.across⟩,nx,nz⟩

end OrderFour.Advance
