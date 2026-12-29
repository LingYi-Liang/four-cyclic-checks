import OrderFour.ColumnCentre
import OrderFour.RebasedRows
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

variable {m : Pattern t} (c : Centre t m)
variable {h : HiddenRun t i} (o : ColumnBase h)

include o in
theorem ColumnBase.anchor (l : Fin 3) (hx : x ∈ Q (h.r (o.r l))) :
    boxAt q (j.val+1) (k.val+1) (child 3 j.val 0 (o.perm l)) 0 (x-o.w) ∧
      colour t.eq (x-o.w)=(l.val:ZMod 4) := by
  let n := h.r (o.r l)
  have hp := t.dep.cp n _ hx _ (t.repr n)
  have hq := t.dep.cq n _ hx _ (t.repr n)
  have d := (h.run (o.r l)).1
  have l0 : t.dep.l n=j.rev.val := d.1
  have r0 : t.dep.r n=k.rev.val := d.2.1
  rw [l0,show a-j.rev.val=j.val+1 by rw [Fin.val_rev];omega] at hp
  rw [r0,show b-k.rev.val=k.val+1 by rw [Fin.val_rev];omega] at hq
  obtain ⟨p0,q0⟩ := o.prefixes (o.r l)
  have dj := (pow_dvd_pow 3 j.isLt).trans t.first
  have pq := (same_slides o.w).mpr hp
  have pair := same_letter.mp ((node_iff dj).mpr pq)
  refine ⟨⟨(at_child _).mpr ⟨?_,pair.2⟩,?_⟩,?_⟩
  · exact (slide_node ((pow_dvd_pow 3 j.isLt.le).trans t.first)).mpr
      (same_join (hp.before (Nat.le_succ _)) p0)
  · exact (slide_node ((pow_dvd_pow q k.isLt).trans t.second)).mpr (same_join hq q0)
  rw [map_sub,h.data.same_column (h.run _).2.1 x hx]
  exact o.key l

include c in
theorem Centre.six :
    Ternary.six t.eq (relocate D c.w) q j.rev.val k.rev.val 0 =
      ⟨m.m+m.l,m.m,m.m,m.l,m.l,m.l⟩ := by
  simp only [Ternary.six,c.distribution]
  simp [add_comm]

def normalizedLayout (pr : Primes 3 q) :
    Layout q a b j.rev.val k.rev.val j.val k.val t.eq
      (relocate A c.w) (relocate B o.w) (relocate D c.w) where
  primes := pr
  size := t.eq.trans (congrArg (4*·) t.size)
  split3 := by rw [Fin.val_rev];omega
  splitQ := by rw [Fin.val_rev];omega
  odd := t.odd
  sp := shifted_spectrum t.sp c.w o.w
  whole := c.parent_set
  narrow := by
    intro x hx ne
    obtain ⟨y,hy,rfl⟩ := unpack hx
    rw [map_sub,c.tone,sub_ne_zero] at ne
    obtain ⟨l,r⟩ := m.narrow y hy ne
    exact ⟨(c.left hy).mpr l,(c.right hy).mpr r⟩
  cross := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := unpack hx
    exact (m.cross y hy).imp (c.left hy).mpr (c.right hy).mpr
  arm := by
    obtain ⟨y,hy,k⟩ := m.openArm
    exact ⟨y-c.w,(in_slide y c.w).mpr hy,fun e => k ((c.right hy).mp e)⟩
  tag := o.perm
  packet := fun l => relocate (Q (h.r (o.r l))) o.w
  sat := fun l => shifted_saturation (t.original h.data.many (h.run _).2.1) c.w o.w
  anchors := by
    intro l x m
    obtain ⟨y,hy,rfl⟩ := unpack m
    exact o.anchor l hy

end OrderFour.Ternary
