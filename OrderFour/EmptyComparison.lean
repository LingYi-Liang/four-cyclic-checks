import OrderFour.HalfWave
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

structure EmptyComparison (g : ManyColours t i) (l n : ι)
    (L H : ZMod (index p q j k)) : Prop where
  gl : sameGroup t.dep j k D l
  pl : P l=D
  gn : sameGroup t.dep j k D n
  pn : P n=D
  miss : ¬Present t L
  other : ¬Present t H
  delta : ∀ x z, Joint t x z →
    t.coeff x z (t.key l)-t.coeff x z (t.key n)=t.coeff x z L-t.coeff x z H

def Identified (t : Interior M A B D e P Q f π ρ j k) (m l n : ι)
    (L : ZMod (index p q j k)) (x z : ZMod N) : Prop :=
  HalfWave t m L x z ∧ colour t.eq (f l) ∈ palette t.eq (Q m) ∧
    colour t.eq (f n) ∉ palette t.eq (Q m)

variable (c : EmptyComparison g l n L H)
include c

theorem EmptyComparison.swap : EmptyComparison g n l H L :=
  ⟨c.gn,c.pn,c.gl,c.pl,c.other,c.miss,fun x z h => by
    have := c.delta x z h;omega⟩

theorem EmptyComparison.identify (d : Detected t (f l) (f n) x z)
    (carry : Carries t x z L) (zero : t.coeff x z H=0) :
    ∃ m, Identified t m l n L x z := by
  obtain ⟨m,gm,key,hx,hz,size⟩ := carry
  have w0 : HalfWave t m L x z := ⟨gm,key,size,hx,hz,d.2.1⟩
  have equal := c.delta _ _ d.1
  rw [g.full_value d.1 c.gl c.pl rfl,g.full_value d.1 c.gn c.pn rfl,
    zero,sub_zero,← key,t.single g.reduced d.1.hx d.1.left d.1.right gm hx,
    Rect.weight,if_pos ⟨hx,hz⟩] at equal
  change _ = ((Q m).card:ℤ)*contrast M e x z (f m) at equal
  have same : contrast M e x z (f m)=contrast M e x z (f l) := by
    have ne := d.2.2
    have pos := card_pos.mpr (t.partition.sat i).nt
    rcases pair_values x z (f l) M e with a|a <;>
      rcases pair_values x z (f n) M e with b|b <;>
      rcases pair_values x z (f m) M e with h|h <;>
      simp only [a,b,h,mul_one,mul_neg_one] at ne equal ⊢ <;> omega
  refine ⟨m,w0,w0.label same,?_⟩
  intro mem
  obtain ⟨y,hy,h⟩ := mem_image.mp mem
  exact d.2.2 (same.symm.trans ((w0.tone (t.repr _) hy).trans
    ((compare_sign _ _).mpr ((same_label_score t.eq e h x).trans
      (same_label_score t.eq e h z).symm))))

theorem EmptyComparison.obtain_wave (d : Detected t (f l) (f n) x z) :
    (∃ m, Identified t m l n L x z) ∨ (∃ m, Identified t m n l H x z) := by
  rcases g.across d.1 c.gl c.pl c.gn c.pn d.2.2 c.miss c.other
    (c.delta _ _ d.1) with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl (c.identify d a b)
  exact Or.inr (c.swap.identify ⟨d.1,d.2.1,d.2.2.symm⟩ a b)

end OrderFour.Advance
