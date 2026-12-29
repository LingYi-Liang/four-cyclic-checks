import OrderFour.LastTable
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast
variable {ι : Type} [Fintype ι] {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N}
variable {j : ℕ} [NeZero p]

variable {i k : ι} {digit : ZMod N → Fin p}


variable (t : LastTable M A B e P Q f j digit D)

omit [NeZero p] [Fintype ι] in
theorem via_third (M : ℕ) (e : Bool) (x z t y : ZMod N) :
    colourSign M e x y * colourSign M e z y =
      (colourSign M e t y * colourSign M e x y) * (colourSign M e t y * colourSign M e z y) := by
  rw [mul_mul_mul_comm (colourSign M e t y),sign_square,one_mul]

include t

theorem LastTable.same_support (sub : P i ⊆ D) (hx : x ∈ P i) (hz : z ∈ P i)
    (ne : digit x≠digit z) (n : ℕ) :
    ∃ k, t.group k ∧ label p j f k=label p j f i+n • (↑(p^j:ℕ):ZMod (p^(j+1))) ∧
      P k=P i ∧ (Q k).card=(Q i).card := by
  obtain ⟨k,eq,gk,ux,uz,card⟩ := t.forced (sub hx) (sub hz) ne hx hz n
  have le : P i ⊆ P k := by
    intro w hw
    by_cases ww : digit x=digit w
    · exact (t.propagate sub gk hz hw (fun e => ne (ww.trans e.symm)) uz n eq).1
    · exact (t.propagate sub gk hx hw ww ux n eq).1
  have same : (P i).card=(P k).card := by
    have prod := (t.part.sat i).size.trans (t.part.sat k).size.symm
    rw [card] at prod
    exact Nat.mul_right_cancel (card_pos.mpr (t.part.sat k).nt) prod
  exact ⟨k,gk,eq,(eq_of_subset_of_card_le le same.ge).symm,card.symm⟩

theorem LastTable.same_sign (sub : P i ⊆ D) (hx : x ∈ P i) (hz : z ∈ P i)
    (ne : digit x≠digit z) (gk : t.group k)
    (n : ℕ) (eq : label p j f k=label p j f i+n • (↑(p^j:ℕ):ZMod (p^(j+1))))
    (same : P k=P i) (size : (Q k).card=(Q i).card)
    (y) (hy : y ∈ P i) (w) (hw : w ∈ P i) :
    colourSign M e y (f k)*colourSign M e w (f k) =
    colourSign M e y (f i)*colourSign M e w (f i) := by
  have separated (a) (ha : a ∈ P i) (b) (hb : b ∈ P i) (h : digit a≠digit b) :
      colourSign M e a (f k)*colourSign M e b (f k) =
      colourSign M e a (f i)*colourSign M e b (f i) := by
    have m : a ∈ P k := same ▸ ha
    have l := (t.propagate sub gk ha hb h m n eq).2
    rw [Rect.weight,Rect.weight,if_pos ⟨m,show b ∈ P k from same ▸ hb⟩,if_pos ⟨ha,hb⟩,size] at l
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (card_pos.mpr (t.part.sat i).nt).ne') l
  by_cases h : digit y=digit w
  case neg => exact separated y hy w hw h
  obtain ⟨r,hr,u⟩ : ∃ r ∈ P i, digit r ≠ digit y := by
    by_cases v : digit x=digit y
    · exact ⟨z,hz,fun e => ne (v.trans e.symm)⟩
    exact ⟨x,hx,v⟩
  rw [via_third M e y w r (f k),via_third M e y w r (f i),separated r hr y hy u,
    separated r hr w hw (fun l => u (l.trans h.symm))]

end OrderFour.Advance
