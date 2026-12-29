import OrderFour.TwoColours
import OrderFour.Restore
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



variable {t} {H : Fin p → Fin q → ℤ}

variable (v : Witness t i x z) (red : t.Reduced) (full : P i=D) {c : ZMod 4}

omit [NeZero p] [NeZero q] [Fintype ι] in
theorem same_weight (t : Interior M A B D e P Q f π ρ j k) (hy : y ∈ P m) (hw : w ∈ P m)
    (same : colour t.eq y=colour t.eq w) :
    Rect.weight M e P Q f y w m=((Q m).card:ℤ) := by
  rw [Rect.weight,if_pos ⟨hy,hw⟩,same_sign t.eq e same,sign_square,mul_one]

include v red full

theorem Witness.on_diag (hy : y ∈ patch t.eq D c) (hw : w ∈ patch t.eq D c)
    (l : digitsOf π y j.rev.val ≠ digitsOf π w j.rev.val)
    (r : digitsOf ρ y k.rev.val ≠ digitsOf ρ w k.rev.val)
    {u : Fin p} {s : Fin q} (nz : panel t i x z u s ≠ 0) :
    panel t i y w u s=((Q i).card:ℤ) := by
  obtain ⟨m,gm,eq,support⟩ := v.locate red (full_support full) nz
  have a := (t.partition.sat m).size.trans (t.partition.sat i).size.symm
  rw [support] at a
  have tsize := Nat.mul_left_cancel (card_pos.mpr (t.partition.sat i).nr) a
  rw [full] at support
  obtain ⟨dy,ey⟩ := mem_filter.mp hy
  obtain ⟨dw,ew⟩ := mem_filter.mp hw
  have my : y ∈ P m := by rw [support];exact dy
  have mw : w ∈ P m := by rw [support];exact dw
  change t.coeff y w (location t i u s)=_
  rw [← eq,t.single red dy l r gm my,same_weight t my mw (ey.trans ew.symm),tsize]

theorem Witness.off_diag (hy : y ∈ patch t.eq D c) (hw : w ∈ patch t.eq D c)
    (l : digitsOf π y j.rev.val ≠ digitsOf π w j.rev.val)
    (r : digitsOf ρ y k.rev.val ≠ digitsOf ρ w k.rev.val)
    {u : Fin p} {s : Fin q} (zero : panel t i x z u s = 0)
    (nz : panel t i y w u s ≠ 0) :
    ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧
      P m=patch t.eq D c ∧ panel t i y w u s=((Q m).card:ℤ) := by
  have exists_wave : ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧
      y ∈ P m ∧ w ∈ P m := by
    by_contra! no
    exact nz (t.absent (mem_filter.mp hy).1 l r _ no)
  obtain ⟨m,gm,eq,my,mw⟩ := exists_wave
  have support := v.component full gm (v.not_whole red full u s zero gm eq) hy my
  refine ⟨m,gm,eq,support,?_⟩
  change t.coeff y w (location t i u s)=_
  rw [← eq,t.single red (mem_filter.mp hy).1 l r gm my,
      same_weight t my mw ((mem_filter.mp hy).2.trans (mem_filter.mp hw).2.symm)]

theorem Witness.counted (hy : y ∈ patch t.eq D c) (hw : w ∈ patch t.eq D c)
    (l : digitsOf π y j.rev.val ≠ digitsOf π w j.rev.val)
    (r : digitsOf ρ y k.rev.val ≠ digitsOf ρ w k.rev.val)
    (lt : (patch t.eq D c).card < D.card)
    (diag : Diagonal H) (scale : ∀ u s, panel t i x z u s=((Q i).card:ℤ)*H u s) :
    D.card=2*(patch t.eq D c).card ∧
    ∃ plus minus : Fin p → Fin q → ℤ, Parallel plus ∧ Parallel minus ∧
      ∀ u s, (plus u s=0 ∨ plus u s=1) ∧ (minus u s=0 ∨ minus u s=1) ∧
        H u s=plus u s-minus u s ∧
        panel t i y w u s=((Q i).card:ℤ)*(plus u s+minus u s) := by
  let U := patch t.eq D c
  have pU : 0<(U.card:ℤ) := by exact_mod_cast card_pos.mpr (show U.Nonempty from ⟨y,hy⟩)
  have nt : 0<((Q i).card:ℤ) := by exact_mod_cast card_pos.mpr (t.partition.sat i).nt
  have size := (t.partition.sat i).size
  rw [full] at size
  have ar : (D.card:ℤ)*(Q i).card=B.card := by exact_mod_cast size
  have ha : Additive H := by
    intro a b s k
    apply mul_left_cancel₀ nt.ne'
    rw [mul_add,mul_add,← scale,← scale,← scale,← scale,v.additive]
  let L := fun a b => (U.card:ℤ)*panel t i y w a b
  have raw : Additive (panel t i y w) :=
    t.additive (mem_filter.mp hy).1 (mem_filter.mp hw).1 l r _
  have hl : Additive L := by
    intro a b s k
    unfold L;rw [← mul_add,← mul_add,raw]
  have less : (U.card:ℤ)*(Q i).card<(B.card:ℤ) := by
    rw [← ar];exact mul_lt_mul_of_pos_right (by exact_mod_cast lt) nt
  have one (u s) (nz : H u s≠0) : L u s=(U.card:ℤ)*(Q i).card := by
    unfold L
    rw [v.on_diag red full hy hw l r (by rw [scale];exact mul_ne_zero nt.ne' nz)]
  have off (u s) (h : H u s=0) : L u s=0 ∨ L u s=B.card := by
    unfold L
    by_cases z : panel t i y w u s=0
    · left;rw [z,mul_zero]
    obtain ⟨m,_,_,support,count⟩ := v.off_diag red full hy hw l r
      (by rw [scale,h,mul_zero]) z
    right
    have sz := (t.partition.sat m).size
    rw [support] at sz
    rw [count];exact_mod_cast sz
  obtain ⟨half,plus,minus,a,b,h⟩ := diagonal_restore diag ha hl (mul_pos pU nt) less one off
  refine ⟨?_,plus,minus,a,b,fun u s => ?_⟩
  · rw [← ar,← mul_assoc] at half
    exact_mod_cast (mul_right_cancel₀ nt.ne' half)
  obtain ⟨l,r,g,n⟩ := h u s
  refine ⟨l,r,g,?_⟩
  apply mul_left_cancel₀ pU.ne'
  rw [← mul_assoc];exact n

end OrderFour.Advance
