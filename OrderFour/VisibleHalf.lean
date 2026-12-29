import OrderFour.InteriorEntries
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



open Changes

variable (g : ManyColours t i)

variable {L L' : ZMod (index p q j k)} {l n : ι}

def Carries (t : Interior M A B D e P Q f π ρ j k) (x z : ZMod N) (L : ZMod (index p q j k)) :=
  ∃ m, sameGroup t.dep j k D m ∧ t.key m=L ∧ x ∈ P m ∧ z ∈ P m ∧
    D.card=2*(P m).card

include g

theorem ManyColours.exactly_half (pair : Joint t x z)
    (diff : colour t.eq x≠colour t.eq z) (left : ¬Present t L) (right : ¬Present t L')
    (gap : |t.coeff x z L-t.coeff x z L'|=2*((Q i).card:ℤ)) :
    (Carries t x z L ∧ t.coeff x z L'=0) ∨
    (Carries t x z L' ∧ t.coeff x z L=0) := by
  have pos := card_pos.mpr (t.partition.sat i).nt
  by_cases l : t.coeff x z L=0
  · have r : t.coeff x z L'≠0 := by intro h;rw [h,l,sub_zero,abs_zero] at gap;omega
    obtain ⟨m,gm,key,hx,hz,_,size,_⟩ := g.off_value pair right r
    rw [l,zero_sub,abs_neg,size] at gap
    exact Or.inr ⟨⟨m,gm,key,hx,hz,g.half gm (by omega)⟩,l⟩
  obtain ⟨m,gm,key,hx,hz,nm,size,large⟩ := g.off_value pair left l
  by_cases r : t.coeff x z L'=0
  · rw [r,sub_zero,size] at gap
    exact Or.inl ⟨⟨m,gm,key,hx,hz,g.half gm (by omega)⟩,r⟩
  obtain ⟨n,gn,_,nx,nz,nn,size',_⟩ := g.off_value pair right r
  have h := paired_eq gm gn nm nn hx hz nx nz diff
  have equal := (t.partition.sat m).size.trans (t.partition.sat n).size.symm
  rw [← h] at equal
  rw [← Nat.mul_left_cancel (card_pos.mpr (t.partition.sat m).nr) equal] at size'
  rw [abs_eq_max_neg] at gap size size'
  omega

theorem ManyColours.jump (pair : Joint t x z)
    (gl : sameGroup t.dep j k D l) (pl : P l=D)
    (gn : sameGroup t.dep j k D n) (pn : P n=D)
    (ne : contrast M e x z (f l)≠contrast M e x z (f n)) :
    colour t.eq x≠colour t.eq z ∧
      |t.coeff x z (t.key l)-t.coeff x z (t.key n)|=2*((Q i).card:ℤ) := by
  have d : colour t.eq x≠colour t.eq z := by
    intro h
    apply ne
    rw [contrast,contrast,same_sign t.eq e h,same_sign t.eq e h,sign_square,sign_square]
  refine ⟨d,?_⟩
  rw [g.full_value pair gl pl rfl,g.full_value pair gn pn rfl,abs_eq_max_neg]
  rcases pair_values x z (f l) M e with a|a <;>
    rcases pair_values x z (f n) M e with b|b <;> rw [a,b] at ne ⊢ <;>
      simp only [mul_one,mul_neg_one] <;> omega

theorem ManyColours.across (pair : Joint t x z)
    (gl : sameGroup t.dep j k D l) (pl : P l=D)
    (gn : sameGroup t.dep j k D n) (pn : P n=D)
    (ne : contrast M e x z (f l)≠contrast M e x z (f n))
    (left : ¬Present t L) (right : ¬Present t L')
    (eq : t.coeff x z (t.key l)-t.coeff x z (t.key n)=t.coeff x z L-t.coeff x z L') :
    (Carries t x z L ∧ t.coeff x z L'=0) ∨
    (Carries t x z L' ∧ t.coeff x z L=0) := by
  obtain ⟨d,gap⟩ := g.jump pair gl pl gn pn ne
  rw [eq] at gap
  exact g.exactly_half pair d left right gap

end OrderFour.Advance
