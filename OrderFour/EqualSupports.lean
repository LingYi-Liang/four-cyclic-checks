import OrderFour.ConstantLine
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
variable [Fintype ι]


variable {t} (v : Witness t i x z)


def location (t : Interior M A B D e P Q f π ρ j k) (i : ι) (u : Fin p) (s : Fin q) :=
  let n := index p q j k
  t.key i + u.val • (↑(n/p):ZMod n)+s.val • (↑(n/q):ZMod n)

def uniformSupport (t : Interior M A B D e P Q f π ρ j k) (i : ι) :=
  ∀ m, sameGroup t.dep j k D m → P i ⊆ P m →
    ∀ u s, t.key m=location t i u s → P m=P i

def noWhole (t : Interior M A B D e P Q f π ρ j k) (i : ι) :=
  ∀ m, sameGroup t.dep j k D m → ∀ u s, t.key m=location t i u s → P m≠D

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem full_support (full : P i=D) : uniformSupport t i := by
  intro m gm le _ _ _
  rw [full] at le ⊢
  exact Subset.antisymm gm.2.2 le

include v
omit [Fintype ι] in
theorem Witness.proper_support (free : noWhole t i)
    (diff : colour t.eq x ≠ colour t.eq z) : uniformSupport t i := by
  intro m gm sub u s h
  refine Subset.antisymm ?_ sub
  obtain ⟨a,b,cols⟩ := proper_colours t.sp t.eq t.odd (t.partition.sat m) gm.2.2 t.sub
    (fun _ hx _ hz _ hy _ hw => t.divisor gm hx hz hy hw) (free m gm u s h)
  have xx := cols x (sub v.hx)
  have zz := cols z (sub v.hz)
  intro y hy
  have one : colour t.eq y=colour t.eq x ∨ colour t.eq y=colour t.eq z := by
    have := cols _ hy
    grind
  apply (t.saturated_colour v.group (gm.2.2 hy)).mpr
  rcases one with e|e
  · rw [e];exact mem_image_of_mem _ v.hx
  · rw [e];exact mem_image_of_mem _ v.hz

theorem Witness.entry (red : t.Reduced) (fixed : uniformSupport t i) (u : Fin p) (s : Fin q) :
    panel t i x z u s=0 ∨ |panel t i x z u s|=((Q i).card:ℤ) := by
  by_cases zero : t.coeff x z (location t i u s)=0
  · exact Or.inl zero
  obtain ⟨m,gm,eq,sub,count⟩ := v.find red zero
  have mn := fixed m gm sub u s eq
  have a := (t.partition.sat m).size.trans (t.partition.sat i).size.symm
  rw [mn] at a
  rw [Nat.mul_left_cancel (card_pos.mpr (t.partition.sat i).nr) a] at count
  exact Or.inr count

omit v [Fintype ι] [NeZero p] [NeZero q] in
theorem normalize {I J : Type*} (f : I → J → ℤ) (a : ℤ) (pos : 0<a)
    (eq : Additive f) (vals : ∀ i j, f i j=0 ∨ |f i j|=a) :
    Parallel f ∨ ∃ h, Diagonal h ∧ ∀ i j, f i j=a*h i j := by
  let h (i : I) (j : J) := if f i j=0 then (0:ℤ) else if f i j=a then 1 else -1
  have hl (i j) : -1≤h i j ∧ h i j≤1 := by unfold h;split_ifs <;> omega
  have scale (i j) : f i j=a*h i j := by
    have m := vals i j
    unfold h
    rw [abs_eq_max_neg] at m
    split_ifs <;> simp only [mul_zero,mul_one,mul_neg] <;> omega
  have add : Additive h := by
    intro i k j l
    apply mul_left_cancel₀ pos.ne'
    rw [mul_add,mul_add,← scale,← scale,← scale,← scale,eq]
  rcases add.sign hl with a|b
  · left
    rcases a with x|y
    · exact Or.inl fun i k j => by rw [scale,scale,x i k]
    · exact Or.inr fun i j l => by rw [scale,scale,y i j l]
  exact Or.inr ⟨h,b,scale⟩

theorem Witness.alternative (red : t.Reduced) (fixed : uniformSupport t i) :
    Move M A B D e P Q i π ρ j k ∨
      ∃ w, Diagonal w ∧ ∀ u s, panel t i x z u s=((Q i).card:ℤ)*w u s := by
  have pos : 0<((Q i).card:ℤ) := by exact_mod_cast card_pos.mpr (t.partition.sat i).nt
  exact (normalize _ _ pos v.additive (v.entry red fixed)).imp_left (v.line red)

end OrderFour.Advance
