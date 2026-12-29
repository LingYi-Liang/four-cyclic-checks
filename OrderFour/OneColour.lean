import OrderFour.RealLine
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

omit [NeZero p] [NeZero q] [Fintype ι] in
theorem same_sign (eq : N=4*M) (e : Bool) (same : colour eq x=colour eq z) (y : ZMod N) :
    colourSign M e x y=colourSign M e z y := by
  have bits : lowBit x=lowBit z := by rw [← colour_low eq,same,colour_low eq]
  have dz := (cofactor_kernel eq (colour eq) (x-z)).mpr (by rw [map_sub,same,sub_self])
  have g : M^2 • (x*y)=M^2 • (z*y) := by
    rw [← sub_eq_zero,← nsmul_sub,← sub_mul,pow_two,mul_smul,nsmul_eq_mul M ((x-z)*y),
      ← mul_assoc,← nsmul_eq_mul M (x-z),dz,zero_mul,smul_zero]
  have he : vertical M e x y=vertical M e z y := by rw [vertical,vertical,g,bits]
  unfold colourSign
  split_ifs <;> first | rfl | grind

omit [NeZero p] [NeZero q] [Fintype ι] in
theorem one_rank (eq : N=4*M) (odd : Odd M)
    (same : ∀ x ∈ D, ∀ z ∈ D, colour eq x=colour eq z) :
    RankOne (vertical M e) D W := by
  intro x hx z hz y _ w _
  rw [vertical_cross eq odd,same_sign eq e (same x hx z hz) y,
    same_sign eq e (same x hx z hz) w,sign_square,sign_square]

include t


omit [NeZero p] [NeZero q] [Fintype ι] in
theorem Interior.solid (same : ∀ x ∈ D, ∀ z ∈ D, colour t.eq x=colour t.eq z)
    (gi : sameGroup t.dep j k D i) : P i=D := by
  apply Subset.antisymm gi.2.2
  obtain ⟨x,hx⟩ := (t.partition.sat i).nr
  intro z hz
  apply (t.saturated_colour gi hz).mpr
  rw [same _ hz _ (gi.2.2 hx)]
  exact mem_image_of_mem _ hx

theorem Interior.find_line
    (gi : sameGroup t.dep j k D i)
    (same : ∀ x ∈ D, ∀ z ∈ D, colour t.eq x=colour t.eq z)
    (hx : x ∈ D) (hz : z ∈ D)
    (l : digitsOf π x j.rev.val≠digitsOf π z j.rev.val)
    (r : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val) :
    let n := index p q j k
    (∀ a : Fin p, ∃ m, sameGroup t.dep j k D m ∧
      t.key m=t.key i+a.val • (↑(n/p):ZMod n)) ∨
    (∀ b : Fin q, ∃ m, sameGroup t.dep j k D m ∧
      t.key m=t.key i+b.val • (↑(n/q):ZMod n)) := by
  let n := index p q j k
  have pos (m) : 0 ≤ Rect.weight M e P Q f x z m := by
    rw [Rect.weight,same_sign _ _ (same x hx z hz),sign_square,mul_one]
    split <;> omega
  have nz : 0 < t.coeff x z (t.key i) := by
    refine sum_pos' (fun m _ => pos m) ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,?_⟩
    have hs := card_pos.mpr (t.partition.sat i).nt
    rw [Rect.weight,t.solid same gi,if_pos ⟨hx,hz⟩,
      same_sign _ _ (same x hx z hz),sign_square,mul_one]
    omega
  have exist (w : ZMod n) (good : 0<t.coeff x z w) :
      ∃ m, sameGroup t.dep j k D m ∧ t.key m=w := by
    by_contra! no
    exact good.ne' (t.absent hx l r _ (fun m g he => (no m g he).elim))
  let g := orbit p q (t.coeff x z) (↑(n/p)) (↑(n/q)) (t.key i)
  have nn (a b) : 0≤g a b := sum_nonneg (fun m _ => pos m)
  have origin : 0<g 0 0 := by simpa [g,orbit] using nz
  rcases (t.additive hx hz l r (t.key i)).positive nn 0 0 origin with h|h
  · left
    exact fun a => exist _ (by simpa [g,orbit] using h a)
  · right
    exact fun b => exist _ (by simpa [g,orbit] using h b)

end OrderFour.Advance
