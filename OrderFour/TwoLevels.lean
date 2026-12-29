import OrderFour.Quiet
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





variable {t} [Fintype ι] (v : Quiet t i x z y) (red : t.Reduced)

omit [NeZero N] [NeZero p] [NeZero q] [Fintype ι] in
theorem crossing {I J : Type} (A : I → J → ℤ) (add : Additive A)
    {l h : ℤ} (pos : 0<l) (lt : l<h)
    (vals : ∀ i j, A i j=0 ∨ A i j=l ∨ A i j=h)
    (i : I) (j : J) (at0 : A i j=l) :
    (∀ u, A u j=l) ∨ (∀ s, A i s=l) ∨
    ∃ u s, u≠i ∧ s≠j ∧ A u s=l ∧ (A u j=h ∨ A i s=h) := by
  by_cases a : ∀ u, A u j=l
  · exact Or.inl a
  by_cases b : ∀ s, A i s=l
  · exact Or.inr (Or.inl b)
  push Not at a b
  obtain ⟨u,hu⟩ := a
  obtain ⟨s,hs⟩ := b
  have := vals u j
  have := vals i s
  have := vals u s
  have := add i u j s
  exact Or.inr (Or.inr ⟨u,s,fun t => hu (t ▸ at0),fun t => hs (t ▸ at0),by omega⟩)

def vTable (t : Interior M A B D e P Q f π ρ j k) (i : ι) (x z : ZMod N) :=
  fun u s => ((colourClass t x).card:ℤ)*panel t i x z u s

def smallWeight (t : Interior M A B D e P Q f π ρ j k) (i : ι) (x : ZMod N) :=
  ((colourClass t x).card:ℤ)*(Q i).card

include v
omit [Fintype ι] in
theorem Quiet.size : 0<smallWeight t i x ∧ smallWeight t i x<B.card := by
  have sub : colourClass t x ⊆ D := filter_subset _ _
  have strict : (colourClass t x).card<D.card :=
    card_lt_card ⟨sub,fun m => (mem_sdiff.mp v.other_mem).2 (m v.hy)⟩
  have pos := card_pos.mpr (show (colourClass t x).Nonempty from ⟨x,v.left_mem⟩)
  have eq := (t.partition.sat i).size
  have nt := card_pos.mpr (t.partition.sat i).nt
  rw [v.full] at eq
  unfold smallWeight
  constructor
  · exact_mod_cast Nat.mul_pos pos nt
  · rw [← eq]
    exact_mod_cast Nat.mul_lt_mul_of_pos_right strict nt

theorem Quiet.additive : Additive (vTable t i x z) := by
  have h : Additive (panel t i x z) := t.additive v.hx v.hz v.left v.right (t.key i)
  intro a b c d
  unfold vTable
  rw [← mul_add,← mul_add,h]

include red

theorem Quiet.data (u : Fin p) (s : Fin q) :
    vTable t i x z u s=0 ∨
    (∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧
      ((P m=D ∧ vTable t i x z u s=smallWeight t i x) ∨
       (P m=colourClass t x ∧ vTable t i x z u s=B.card))) := by
  by_cases hit : ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧
      x ∈ P m ∧ z ∈ P m
  case neg =>
    push Not at hit
    left
    change _ * t.coeff x z (location t i u s)=0
    rw [t.absent v.hx v.left v.right _ hit,mul_zero]
  obtain ⟨m,g,eq,hx,hz⟩ := hit
  have ee : panel t i x z u s = ((Q m).card:ℤ) := by
    change t.coeff x z (location t i u s)=_
    rw [← eq,t.single red v.hx v.left v.right g hx,same_weight t hx hz v.like]
  refine Or.inr ⟨m,g,eq,?_⟩
  rcases v.partition g hx with a|a
  · left
    have mass := (t.partition.sat m).size.trans (t.partition.sat i).size.symm
    rw [a,v.full] at mass
    have ne := card_pos.mpr (show D.Nonempty from ⟨x,v.hx⟩)
    exact ⟨a,by rw [vTable,ee,Nat.mul_left_cancel ne mass];rfl⟩
  · right
    have mass := (t.partition.sat m).size
    rw [a] at mass
    exact ⟨a,by rw [vTable,ee];exact_mod_cast mass⟩

theorem Quiet.base : vTable t i x z 0 0=smallWeight t i x := by
  have hx : x ∈ P i := by rw [v.full];exact v.hx
  have hz : z ∈ P i := by rw [v.full];exact v.hz
  simp only [vTable,smallWeight,panel,orbit,Fin.val_zero,zero_smul,add_zero]
  rw [t.single red v.hx v.left v.right v.group hx,same_weight t hx hz v.like]

end OrderFour.Advance
