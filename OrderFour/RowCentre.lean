import OrderFour.Recenter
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


abbrev Pattern (t : Interior M A B D e P Q f π ρ j k) :=
  HiddenRows t.eq D (primary π j) (primary ρ k)

structure Centre (t : Interior M A B D e P Q f π ρ j k) (m : Pattern t) where
  z : ZMod N
  hz : z ∈ D
  l : primary π j z=m.u
  r : primary ρ k z=m.v
  w : ZMod N
  tone : colour t.eq w=m.c
  a0 : Same 3 a z w
  b0 : Same q b z w

omit [NeZero q] [NeZero N] in
theorem same_join {p s : ℕ} (h : Same p s x y) (g : Same p s y z) :
    Same p s x z := by
  unfold Same
  rw [← sub_add_sub_cancel x y z]
  exact dvd_add h g

omit [NeZero q] in
theorem centred_digit {p d} [NeZero p]
    {α : ZMod N →+* ZMod (p^d)} {n : Fin d} (div : p^d ∣ N)
    (h : Same p n.rev.val x z) (s : Same p d z w) :
    atNode p (n.rev.val+1) 0 (x-w) ↔ primary α n x=primary α n z := by
  have l : n.rev.val+1≤d := n.rev.isLt
  have dv := (pow_dvd_pow p l).trans div
  rw [slide_node dv]
  have k : Same p (n.rev.val+1) x w ↔ Same p (n.rev.val+1) x z :=
    ⟨fun a => same_join a (s.symm.before l),fun a => same_join a (s.before l)⟩
  rw [k,← node_iff dv,same_letter,
    and_iff_right ((node_iff ((pow_dvd_pow p n.rev.isLt.le).trans div)).mpr h)]
  simp only [primary,digit_eq α n.rev.isLt]

variable (m : Pattern t)

include m in
theorem Pattern.representative (u : Fin 3) : ∃ x ∈ D, primary π j x=u := by
  have good : 0<digit_count t.eq D (primary π j) u m.c := by
    rw [m.shape,if_pos rfl]
    have := m.pm
    have := m.pl
    split <;> omega
  have non := card_pos.mp (Int.natCast_pos.mp good)
  obtain ⟨x,hx⟩ := non
  exact ⟨x,mem_filter.mp (mem_filter.mp hx).1⟩

theorem Pattern.centre : Nonempty (Centre t m) := by
  let k' := m.c+1
  have k0 : k'≠m.c := by simp [k'];decide
  have pos := m.pl
  rw [show m.l=digit_count t.eq D (primary π j) m.u k' by
    rw [m.shape,if_pos rfl,if_neg k0,add_zero]] at pos
  obtain ⟨z,hz⟩ := card_pos.mp (Int.natCast_pos.mp pos)
  obtain ⟨hz,key⟩ := mem_filter.mp hz
  obtain ⟨hz,h⟩ := mem_filter.mp hz
  have same := (m.narrow z hz (fun e => k0 (key.symm.trans e))).2
  obtain ⟨w,zero,left,right⟩ := set_colour t.eq t.odd z m.c
    (show 3^a ∣ M by rw [t.size];exact Nat.dvd_mul_right _ _)
    (show q^b ∣ M by rw [t.size];exact Nat.dvd_mul_left _ _)
  exact ⟨⟨z,hz,h,same,w,zero,left,right⟩⟩

end OrderFour.Ternary
