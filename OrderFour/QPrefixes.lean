import OrderFour.PhysicalGroups
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}


structure Stem (p a u : ℕ) where
  r : ℕ
  h : ℕ
  lo : u+1≤r
  hi : r≤a
  fix : h ≡ 0 [MOD p^(u+1)]

variable {u : ℕ}

def Stem.start (le : u<a) : Stem p a u := ⟨u+1,0,Nat.le_refl _,le,Nat.ModEq.refl _⟩

def Stem.extend (t : Stem p a u) (i : Fin p) : Stem p a u :=
  if f : t.r<a then
    ⟨t.r+1,child p t.r t.h i,Nat.le_succ_of_le t.lo,f,
      ((child_before p t.r t.h i).of_dvd (pow_dvd_pow _ t.lo)).trans t.fix⟩
  else t

theorem Stem.more (t : Stem p a u) (i : Fin p) (lt : t.r<a) :
    (t.extend i).r=t.r+1 ∧ (t.extend i).h=child p t.r t.h i := by
  simp [Stem.extend,lt]

omit [NeZero N] in
theorem Stem.under (t : Stem p a u) (i : Fin p) (m : atNode p (t.r+1) (child p t.r t.h i) x) :
    atNode p (u+1) 0 x :=
  m.weaken (t.lo.trans (Nat.le_succ _)) (((child_before p _ _ i).of_dvd
    (pow_dvd_pow _ t.lo)).trans t.fix)

variable [NeZero q] {v c d : ℕ}
variable (g : Layout q a b u v c d eq A B D)


def Layout.forward : Forward q eq A B D (Stem q b v) where
  remaining := fun t => b-t.r
  counts := fun t => six eq D q u t.r t.h
  columns := fun t => g.listed (b-t.r)
  next := Stem.extend
  parts := fun t => g.groups (b-(t.r+1))
  last := by
    intro x e
    have := x.hi
    rw [show x.r=b by omega,Nat.sub_self]
    exact g.finish_forward _
  old := by
    intro t e
    rw [g.old,show b-(t.r+1)+1=b-t.r by omega]
  child := by
    intro t e i
    rw [(t.more i (by omega)).1,g.pooling]
  down := by
    intro t e i
    rw [(t.more i (by omega)).1]
    omega
  data := by
    intro t e
    have eq' : (fun i => six eq D q u (t.extend i).r (t.extend i).h)=
        (fun i => six eq D q u (t.r+1) (child q t.r t.h i)) := by
      funext i
      rw [(t.more i (by omega)).1,(t.more i (by omega)).2]
    rw [eq']
    exact g.data (by have := t.lo;omega) (by omega) _

end OrderFour.Ternary
