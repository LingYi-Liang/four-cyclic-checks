import OrderFour.ParallelWitness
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
variable [Fintype ι] {u : Fin p} {s : Fin q}
open Changes
variable (g : ManyColours t i)

variable {L H : ZMod (index p q j k)} {l n o : ι} {g : ManyColours t i}
variable {p' q' : ℕ} {α : ZMod N → Fin p'} {β : ZMod N → Fin q'}
variable {x' z' : ZMod N}
variable (c : EmptyComparison g l n L H)

def Supply (t : Interior M A B D e P Q f π ρ j k) (l : ι)
    (L : ZMod (index p q j k)) (u : Prop) :=
  ∃ T, Available M A B D e P Q (sameGroup t.dep j k D) T ∧ Saturated A B (twisted (shearPhase e)) D T ∧
    (∀ y ∈ T, colour t.eq y=colour t.eq (f l) ∧ (y.val:ZMod (index p q j k))=L) ∧
    (u → T=Q l)

omit [Fintype ι] in
theorem Twin.distinct (d : Twin t l n) : l≠n := by
  obtain ⟨_,_,_,_,_,a,_⟩ := d
  rintro rfl
  exact a rfl

variable (g)

include g

theorem ManyColours.stable_tone
    (gl : sameGroup t.dep j k D l) (pl : P l=D)
    (gn : sameGroup t.dep j k D n) (pn : P n=D)
    (gm : sameGroup t.dep j k D m) (pm : P m=D)
    (go : sameGroup t.dep j k D o) (po : P o=D)
    (pair : Joint t x z) (d : contrast M e x z (f l)≠contrast M e x z (f n))
    (eq : t.coeff x z (t.key l)-t.coeff x z (t.key n)=
      t.coeff x z (t.key m)-t.coeff x z (t.key o)) :
    contrast M e x z (f m)=contrast M e x z (f l) := by
  rw [g.full_value pair gl pl rfl,g.full_value pair gn pn rfl,
    g.full_value pair gm pm rfl,g.full_value pair go po rfl,← mul_sub,← mul_sub] at eq
  have pos : ((Q i).card:ℤ)≠0 := by exact_mod_cast (card_pos.mpr (t.partition.sat i).nt).ne'
  have := mul_left_cancel₀ pos eq
  have := pair_values x z (f l) M e
  have := pair_values x z (f m) M e
  have := pair_values x z (f n) M e
  have := pair_values x z (f o) M e
  omega

theorem ManyColours.supply
    (gl : sameGroup t.dep j k D l) (pl : P l=D)
    (gn : sameGroup t.dep j k D n) (pn : P n=D)
    (left : Present t L) (right : Present t H)
    (eq : ∀ x z, Joint t x z →
      t.coeff x z (t.key l)-t.coeff x z (t.key n)=t.coeff x z L-t.coeff x z H)
    (d : Twin t l n) {u : Prop} (initial : u → t.key l=L) :
    Supply t l L u := by
  obtain ⟨m,gm,pm,ml⟩ := left
  obtain ⟨o,go,po,oh⟩ := right
  obtain ⟨x,z,x',z',fork,a,b⟩ := d
  rw [← ml,← oh] at eq
  have same := fork.decoder (g.stable_tone gl pl gn pn gm pm go po fork.left a
    (eq _ _ fork.left)) (g.stable_tone gl pl gn pn gm pm go po fork.right b (eq _ _ fork.right))
  have sat := t.partition.sat m
  rw [pm] at sat
  exact ⟨_,Or.inl ⟨m,gm,pm,rfl⟩,sat,fun y hy =>
    ⟨(g.same_column pm y hy).trans same,(t.address gm hy).trans ml⟩,
    fun h => congrArg Q (g.reduced m gm pm l gl pl (ml.trans (initial h).symm))⟩

variable {v : Fin p} {v' : Fin q}

omit g in
theorem delta_p (a : StateAt t i l u 0) (b : StateAt t i n v 0) (s : Fin q)
    (x z) (d : Joint t x z) :
    t.coeff x z (t.key l)-t.coeff x z (t.key n)=
    t.coeff x z (location t i u s)-t.coeff x z (location t i v s) := by
  rw [a.2.2,b.2.2]
  have ad : Additive (panel t i x z) := t.additive d.hx d.hz d.left d.right _
  have := ad u v 0 s
  change panel t i x z u 0-panel t i x z v 0=panel t i x z u s-panel t i x z v s
  omega

omit g in
theorem delta_q (a : StateAt t i l 0 s) (b : StateAt t i n 0 v') (u : Fin p)
    (x z) (d : Joint t x z) :
    t.coeff x z (t.key l)-t.coeff x z (t.key n)=
    t.coeff x z (location t i u s)-t.coeff x z (location t i u v') := by
  rw [a.2.2,b.2.2]
  exact Ternary.two_columns (show Additive (panel t i x z) from
    t.additive d.hx d.hz d.left d.right _) s v' 0 u

end OrderFour.Advance
