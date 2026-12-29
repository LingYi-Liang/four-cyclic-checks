import OrderFour.QuietMove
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






omit [NeZero p] [NeZero q] [NeZero N] in
theorem cover_two {l : N=4*M} (hx : x ∈ D) (hy : y ∈ D)
    (diff : colour l x≠colour l y) (count : (palette l D).card≤2) :
    ∀ z ∈ D, colour l z=colour l x ∨ colour l z=colour l y := by
  have sub : ({colour l x,colour l y} : Finset (ZMod 4)) ⊆ palette l D :=
    insert_subset_iff.mpr ⟨mem_image_of_mem _ hx,singleton_subset_iff.mpr (mem_image_of_mem _ hy)⟩
  have eq := eq_of_subset_of_card_le sub (by rwa [card_pair diff])
  intro z hz
  have h : colour l z ∈ palette l D := mem_image_of_mem _ hz
  rwa [← eq,mem_insert,mem_singleton] at h

variable [Fintype ι]

theorem Interior.whole_move (p0 : Primes p q) (red : t.Reduced)
    (count : (palette t.eq D).card≤2) (gi : sameGroup t.dep j k D i) (pi : P i=D) :
    Move M A B D e P Q i π ρ j k ∨
      ∃ x z, Witness t i x z ∧ Nonempty (Restoration t i x z) := by
  let r := fun x => digitsOf π x j.rev.val
  let s := fun x => digitsOf ρ x k.rev.val
  by_cases sep : ∃ x ∈ D, ∃ y ∈ D, colour t.eq x≠colour t.eq y ∧ r x≠r y ∧ s x≠s y
  · obtain ⟨x,hx,y,hy,d,l,u⟩ := sep
    have v : Witness t i x y := ⟨gi,pi ▸ hx,pi ▸ hy,l,u,
      fun z hz => cover_two hx hy d count _ (gi.2.2 hz)⟩
    exact (v.two_colour red pi p0 d).imp_right fun ans => ⟨x,y,v,ans⟩
  left
  have no (x) (hx : x ∈ D) (y) (hy : y ∈ D) (ne : colour t.eq x≠colour t.eq y) :
      r x=r y ∨ s x=s y := by
    by_contra! h
    exact sep ⟨x,hx,y,hy,ne,h⟩
  obtain ⟨x,hx⟩ := (t.partition.sat i).nr
  by_cases pfix : ∀ z ∈ P i, r z=r x
  · exact Or.inl ⟨r x,pfix⟩
  by_cases qfix : ∀ z ∈ P i, s z=s x
  · exact Or.inr (Or.inl ⟨s x,qfix⟩)
  push Not at pfix qfix
  obtain ⟨z,hz,a⟩ := pfix
  obtain ⟨w,hw,b⟩ := qfix
  obtain ⟨u,hu,v,hv,l,g⟩ := cross_pair r s z x w x hz hx hw hx a b
  have dx := gi.2.2 hu
  have dz := gi.2.2 hv
  have same : colour t.eq u=colour t.eq v := by
    by_contra n
    exact (no u dx v dz n).elim l g
  by_cases th : ∃ y ∈ D, colour t.eq u≠colour t.eq y
  · obtain ⟨y,hy,dy⟩ := th
    have data : Quiet t i u v y :=
      ⟨gi,pi,dx,dz,hy,same,dy,cover_two dx hy dy count,l,g,no⟩
    exact data.move red p0.odd (p0.odd.trans p0.lt)
  push Not at th
  exact t.solid_move gi (fun _ a _ b => (th _ a).symm.trans (th _ b))

end OrderFour.Advance
