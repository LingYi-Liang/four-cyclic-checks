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

variable {m : Pattern t} (c : Centre t m)
include c

theorem Centre.parents (hx : x ∈ D) :
    boxAt q j.rev.val k.rev.val 0 0 (x-c.w) := by
  have k := t.parent hx c.hz
  exact ⟨(slide_node ((pow_dvd_pow _ j.rev.isLt.le).trans t.first)).mpr
    (same_join k.1 (c.a0.before j.rev.isLt.le)),
    (slide_node ((pow_dvd_pow _ (Fin.isLt _).le).trans t.second)).mpr
    (same_join k.2 (c.b0.before (Fin.isLt _).le))⟩

theorem Centre.parent_set (x : ZMod N) :
    x ∈ relocate D c.w ↔ x ∈ relocate A c.w ∧ boxAt q j.rev.val k.rev.val 0 0 x := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := unpack h
    exact ⟨(in_slide _ _).mpr (t.sub hu),c.parents hu⟩
  rintro ⟨h,l,r⟩
  obtain ⟨u,hu,rfl⟩ := unpack h
  have a := (slide_node ((pow_dvd_pow 3 j.rev.isLt.le).trans t.first)).mp l
  have b := (slide_node ((pow_dvd_pow q k.rev.isLt.le).trans t.second)).mp r
  exact (in_slide _ _).mpr ((t.whole _ c.hz u hu).mpr
    ⟨same_join (c.a0.before j.rev.isLt.le) a.symm,same_join (c.b0.before k.rev.isLt.le) b.symm⟩)

theorem Centre.left (hx : x ∈ D) :
    atNode 3 (j.rev.val+1) 0 (x-c.w) ↔ primary π j x=m.u := by
  rw [← c.l];exact centred_digit t.first (t.parent hx c.hz).1 c.a0

theorem Centre.right (hx : x ∈ D) :
    atNode q (k.rev.val+1) 0 (x-c.w) ↔ primary ρ k x=m.v := by
  rw [← c.r];exact centred_digit t.second (t.parent hx c.hz).2 c.b0

theorem Centre.translate_letter (hx : x ∈ D) (hy : y ∈ D) :
    letter 3 j.rev.val (x-c.w)=letter 3 j.rev.val (y-c.w) ↔ primary π j x=primary π j y := by
  rw [slide_letter ((pow_dvd_pow 3 j.rev.isLt).trans t.first) (t.parent hx hy).1 c.w]
  simp only [primary,digit_eq π j.rev.isLt]

theorem Centre.choose_letter (r : Fin 3) :
    ∃ x ∈ D, letter 3 j.rev.val (x-c.w)=r := by
  choose rep mem key using m.representative
  let f (b) := letter 3 j.rev.val (rep b-c.w)
  have inj : Function.Injective f := by
    intro x y e
    have k := (c.translate_letter (mem x) (mem y)).mp e
    rw [key,key] at k
    exact k
  obtain ⟨u,h⟩ := Finite.surjective_of_injective inj r
  exact ⟨rep u,mem u,h⟩

theorem Centre.distribution (r : Fin 3) (l : Fin 4) :
    byColour t.eq (relocate D c.w) q (j.rev.val+1) k.rev.val (child 3 j.rev.val 0 r) 0 l=
      (if r=0 then m.l else 0)+(if l=0 then m.m else 0) := by
  obtain ⟨y,hy,ry⟩ := c.choose_letter r
  let col := (l.val:ZMod 4)+m.c
  have ln : col=m.c ↔ l=0 := by
    unfold col
    rw [add_eq_right]
    exact ⟨fun h => Fin.ext (by rw [← ZMod.val_natCast_of_lt l.isLt,h];rfl),by rintro rfl;rfl⟩
  have rn : primary π j y=m.u ↔ r=0 := by
    rw [← c.left hy,← child_zero (p:=3) j.rev.val,at_child,and_iff_right (c.parents hy).1,ry]
  simp only [← rn,← ln]
  rw [← m.shape]
  unfold byColour digit_count relocate
  rw [filter_map,card_map,filter_filter]
  congr 2
  ext x
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro hx
  have left (x) (hx : x ∈ D) : boxAt q (j.rev.val+1) k.rev.val (child 3 j.rev.val 0 r) 0
      (x-c.w) ↔ primary π j x=primary π j y := by
    rw [boxAt,and_iff_left (c.parents hx).2,at_child,and_iff_right (c.parents hx).1,← ry]
    exact c.translate_letter hx hy
  change (boxAt q (j.rev.val+1) k.rev.val (child 3 j.rev.val 0 r) 0 (x-c.w) ∧
    (colour t.eq (x-c.w)).val=l.val) ↔ _
  rw [left x hx,map_sub,c.tone]
  apply and_congr_right
  intro _
  unfold col
  rw [← sub_eq_iff_eq_add]
  exact ⟨fun e => by rw [← e,ZMod.natCast_zmod_val],
    fun e => by rw [e,ZMod.val_natCast_of_lt l.isLt]⟩

end OrderFour.Ternary
