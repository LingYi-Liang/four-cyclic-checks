import OrderFour.WholeMove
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






omit [NeZero p] [NeZero q] in
theorem Interior.one_if_proper (count : (palette t.eq D).card≤2)
    (gi : sameGroup t.dep j k D i) (small : P i≠D) :
    ∀ x ∈ P i, ∀ z ∈ P i, colour t.eq x=colour t.eq z := by
  intro x hx z hz
  by_contra diff
  apply small
  refine Subset.antisymm gi.2.2 fun a ha => (t.saturated_colour gi ha).mpr ?_
  rcases cover_two (gi.2.2 hx) (gi.2.2 hz) diff count a ha with e|e
  · rw [e];exact mem_image_of_mem _ hx
  · rw [e];exact mem_image_of_mem _ hz

omit [NeZero p] [NeZero q] in
theorem Interior.only (count : (palette t.eq D).card≤2)
    (gi : sameGroup t.dep j k D i) (none : noWhole t i) :
    uniformSupport t i := by
  intro m gm sub u s h
  have one := t.one_if_proper count gm (none m gm u s h)
  obtain ⟨x,hx⟩ := (t.partition.sat i).nr
  refine Subset.antisymm (fun y hy => (t.saturated_colour gi (gm.2.2 hy)).mpr ?_) sub
  rw [one y hy x (sub hx)]
  exact mem_image_of_mem _ hx

variable [Fintype ι]

theorem Interior.monochrome (red : t.Reduced) (gi : sameGroup t.dep j k D i)
    (single : ∀ x ∈ P i, ∀ z ∈ P i, colour t.eq x=colour t.eq z) (fix : uniformSupport t i) :
    Move M A B D e P Q i π ρ j k := by
  let r := fun x => digitsOf π x j.rev.val
  let s := fun x => digitsOf ρ x k.rev.val
  obtain ⟨x,hx⟩ := (t.partition.sat i).nr
  by_cases pf : ∀ z ∈ P i, r z=r x
  · exact Or.inl ⟨_,pf⟩
  by_cases qf : ∀ z ∈ P i, s z=s x
  · exact Or.inr (Or.inl ⟨_,qf⟩)
  push Not at pf qf
  obtain ⟨z,hz,a⟩ := pf
  obtain ⟨w,hw,b⟩ := qf
  obtain ⟨u,hu,v,hv,l,g⟩ := cross_pair r s z x w x hz hx hw hx a b
  have t0 : Witness t i u v := ⟨gi,hu,hv,l,g,fun _ h => Or.inl (single _ h _ hu)⟩
  rcases t0.alternative red fix with done|⟨H,diag,scale⟩
  · exact done
  obtain ⟨_,i',_,j',_,m,_⟩ := diag.corners
  have eq := scale i' j'
  rw [m,mul_neg_one] at eq
  have pos := card_pos.mpr (t.partition.sat i).nt
  have nneg : 0 ≤ panel t i u v i' j' := by
    unfold panel orbit Interior.coeff groupWeight
    apply sum_nonneg
    intro m _
    rw [Rect.weight,same_sign t.eq e (single u hu v hv),sign_square,mul_one]
    split <;> omega
  omega

theorem Interior.singleton_move (red : t.Reduced) (count : (palette t.eq D).card≤2)
    (gi : sameGroup t.dep j k D i) (small : P i≠D) (none : noWhole t i) :
    Move M A B D e P Q i π ρ j k :=
  t.monochrome red gi (t.one_if_proper count gi small) (t.only count gi none)

end OrderFour.Advance
