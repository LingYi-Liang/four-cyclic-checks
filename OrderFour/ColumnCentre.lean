import OrderFour.RowCentre
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {a b q : ℕ} [NeZero q]
variable {N M : ℕ} [NeZero N] {e : Bool} {A B D : Finset (ZMod N)}
variable {π : ZMod N →+* ZMod (3^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}
variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i : ι}
variable {t : Interior M A B D e P Q f π ρ j k}
variable {x y z w : ZMod N}


omit [NeZero N] [NeZero q] in
private theorem triple (a b c : ZMod 4) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃ d : ZMod 4, ∀ i : Fin 3, a-d=i.val ∨ b-d=i.val ∨ c-d=i.val := by
  revert a b c
  decide +kernel

omit [NeZero N] [NeZero q] in
theorem order_triple (f : Fin 3 → ZMod 4) (inj : Function.Injective f) :
    ∃ d, ∃ r : Fin 3 ≃ Fin 3, ∀ i, f (r i)-d=i.val := by
  obtain ⟨d,h⟩ := triple (f 0) (f 1) (f 2) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide))
  have hit (i : Fin 3) : ∃ j, f j-d=(i.val:ZMod 4) := by
    rcases h i with a|a|a
    · exact ⟨0,a⟩
    · exact ⟨1,a⟩
    exact ⟨2,a⟩
  choose r key using hit
  have one : Function.Injective r := by
    intro i j e
    have u := congrArg ZMod.val ((key i).symm.trans ((congrArg (fun y => f y-d) e).trans (key j)))
    rw [ZMod.val_natCast_of_lt (by omega : i.val<4),ZMod.val_natCast_of_lt (by omega : j.val<4)] at u
    exact Fin.ext u
  exact ⟨d,Equiv.ofBijective r (Finite.injective_iff_bijective.mp one),key⟩

structure ColumnBase (h : HiddenRun t i) where
  w : ZMod N
  a0 : Same 3 a (f (h.r 0)) w
  b0 : Same q b (f (h.r 0)) w
  r : Fin 3 ≃ Fin 3
  key : ∀ l, colour t.eq (f (h.r (r l)))-colour t.eq w=(l.val:ZMod 4)

variable (h : HiddenRun t i)

theorem build_base : Nonempty (ColumnBase h) := by
  obtain ⟨u,r,key⟩ := order_triple _ h.distinct.2
  obtain ⟨w,zero,left,right⟩ := set_colour t.eq t.odd (f (h.r 0)) u
    (show 3^a ∣ M by rw [t.size];exact Nat.dvd_mul_right _ _)
    (show q^b ∣ M by rw [t.size];exact Nat.dvd_mul_left _ _)
  exact ⟨⟨w,left,right,r,fun l => by rw [zero];exact key l⟩⟩

variable {h} (o : ColumnBase h)
include o

theorem ColumnBase.prefixes (l : Fin 3) :
    Same 3 j.val (f (h.r l)) o.w ∧ Same q (k.val+1) (f (h.r l)) o.w := by
  have p := o.a0.before j.isLt.le
  have q := o.b0.before k.isLt
  by_cases d : l=0
  · rw [d];exact ⟨p,q⟩
  have rel := t.near_p (Subset.refl D) (y:=f (h.r l)) (w:=f (h.r 0))
    (h.run l).2.2 (h.run 0).2.2 d
  exact ⟨same_join rel.left p,same_join rel.right q⟩

def ColumnBase.dig (o : ColumnBase h) (l : Fin 3) :=
  letter 3 j.val (f (h.r (o.r l))-o.w)

theorem ColumnBase.one : Function.Injective o.dig := by
  intro u v e
  by_contra d
  have rel := t.near_p (Subset.refl D) (y:=f (h.r (o.r u))) (w:=f (h.r (o.r v)))
    (h.run _).2.2 (h.run _).2.2 (o.r.injective.ne d)
  have lt := (pow_dvd_pow 3 j.isLt).trans t.first
  have same := (slide_letter lt rel.left o.w).mp e
  exact rel.change ((node_iff lt).mp (same_letter.mpr ⟨(node_iff
    ((pow_dvd_pow _ j.isLt.le).trans t.first)).mpr rel.left,same⟩))

def ColumnBase.perm (o : ColumnBase h) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective o.dig (Finite.injective_iff_bijective.mp o.one)

end OrderFour.Ternary
