import OrderFour.ProperQuiet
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

variable [Fintype ι]

def mixedColours (t : Interior M A B D e P Q f π ρ j k) (i : ι) :=
  ∃ x ∈ P i, ∃ y ∈ P i, colour t.eq x≠colour t.eq y

structure OppositeBlocks (t : Interior M A B D e P Q f π ρ j k) (i : ι) where
  x : ZMod N
  z : ZMod N
  data : Witness t i x z
  diff : colour t.eq x≠colour t.eq z
  proper : P i≠D
  none : noWhole t i
  fixed : uniformSupport t i
  H : Fin p → Fin q → ℤ
  diag : Diagonal H
  scale : ∀ a b, panel t i x z a b=((Q i).card:ℤ)*H a b

theorem Interior.active (p0 : Primes p q) (red : t.Reduced) (gi : sameGroup t.dep j k D i)
    (proper : P i≠D) (free : noWhole t i) (multi : mixedColours t i) :
    Move M A B D e P Q i π ρ j k ∨ Nonempty (OppositeBlocks t i) := by
  let r := fun x => digitsOf π x j.rev.val
  let s := fun x => digitsOf ρ x k.rev.val
  have cap := (t.proper gi proper).2
  by_cases sep : ∃ x ∈ P i, ∃ y ∈ P i, colour t.eq x≠colour t.eq y ∧ r x≠r y ∧ s x≠s y
  · obtain ⟨x,hx,y,hy,d,l,u⟩ := sep
    have v : Witness t i x y := ⟨gi,hx,hy,l,u,cover_two hx hy d cap⟩
    have fixed := v.proper_support free d
    rcases v.alternative red fixed with yes|⟨H,h,scale⟩
    · exact Or.inl yes
    exact Or.inr ⟨⟨x,y,v,d,proper,free,fixed,H,h,scale⟩⟩
  left
  have no (x) (hx : x ∈ P i) (y) (hy : y ∈ P i) (ne : colour t.eq x≠colour t.eq y) :
      r x=r y ∨ s x=s y := by
    by_contra! h
    exact sep ⟨x,hx,y,hy,ne,h⟩
  obtain ⟨x,hx,y,hy,d⟩ := multi
  by_cases pfix : ∀ z ∈ P i, r z=r x
  · exact Or.inl ⟨r x,pfix⟩
  by_cases qfix : ∀ z ∈ P i, s z=s x
  · exact Or.inr (Or.inl ⟨s x,qfix⟩)
  push Not at pfix qfix
  obtain ⟨z,hz,a⟩ := pfix
  obtain ⟨w,hw,b⟩ := qfix
  obtain ⟨u,hu,v,hv,l,g⟩ := cross_pair r s z x w x hz hx hw hx a b
  have same : colour t.eq u=colour t.eq v := by
    by_contra n
    exact (no u hu v hv n).elim l g
  obtain ⟨b,hb,ne⟩ : ∃ b ∈ P i, colour t.eq u ≠ colour t.eq b := by
    by_cases h : colour t.eq u=colour t.eq x
    · exact ⟨y,hy,by rw [h];exact d⟩
    exact ⟨x,hx,h⟩
  have v0 : Unseparated t i u v b := ⟨gi,proper,hu,hv,hb,same,ne,l,g,no⟩
  exact v0.move p0.odd (p0.odd.trans p0.lt) red free

theorem Interior.only_proper (p0 : Primes p q) (gi : sameGroup t.dep j k D i)
    (free : ∀ m, sameGroup t.dep j k D m → P m≠D) :
    ∃ m, sameGroup t.dep j k D m ∧
      (Move M A B D e P Q m π ρ j k ∨ Nonempty (OppositeBlocks t m)) := by
  have red : t.Reduced := fun i g eq => (free i g eq).elim
  by_cases some : ∃ m, sameGroup t.dep j k D m ∧ mixedColours t m
  · obtain ⟨m,g,v⟩ := some
    exact ⟨m,g,t.active p0 red g (free m g) (fun n gn _ _ _ => free n gn) v⟩
  have mono (m) (gm : sameGroup t.dep j k D m) :
      ∀ x ∈ P m, ∀ y ∈ P m, colour t.eq x=colour t.eq y := by
    intro x hx y hy
    by_contra ne
    exact some ⟨m,gm,x,hx,y,hy,ne⟩
  refine ⟨i,gi,Or.inl (t.monochrome red gi (mono i gi) ?_)⟩
  intro m g sub _ _ _
  obtain ⟨x,hx⟩ := (t.partition.sat i).nr
  refine Subset.antisymm (fun y hy => (t.saturated_colour gi (g.2.2 hy)).mpr ?_) sub
  rw [mono m g y hy x (sub hx)]
  exact mem_image_of_mem _ hx

end OrderFour.Advance
