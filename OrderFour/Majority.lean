import OrderFour.NeighbourDigits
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

omit [Fintype ι] [NeZero N] [NeZero p] [NeZero q] in
theorem repeat_bool (h : 2<p) (f : Fin p → Bool) : ∃ i j, i≠j ∧ f i=f j := by
  by_contra! n
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact n _ _ ne eq
  have := Fintype.card_le_of_injective f inj
  rw [Fintype.card_bool,Fintype.card_fin] at this
  omega

omit [Fintype ι] [NeZero N] [NeZero p] [NeZero q] in
theorem onto_bool {X : Type*} {f : X → Bool} (h : Varies f) (b : Bool) : ∃ x, f x=b := by
  obtain ⟨x,y,ne⟩ := h
  have aux : ∀ a c b : Bool, a≠c → a=b ∨ c=b := by decide
  exact (aux _ _ b ne).elim (fun k => ⟨x,k⟩) (fun k => ⟨y,k⟩)

variable (v : Witness t i x z) (red : t.Reduced) (fixed : uniformSupport t i)
  (hp : 2<p) (hq : 2<q) (diag : Diagonal H)
  (scale : ∀ u s, panel t i x z u s=((Q i).card:ℤ)*H u s)
include v red fixed hp hq diag scale

/-- A set taking up at least half the support must vary on each
axis in the diagonal case. This proof uses the strict area estimate
and the obstruction to opposite phases of odd order. -/
theorem Witness.major (sub : R ⊆ P i) (large : (P i).card ≤ 2*R.card) :
    ∃ y ∈ R, ∃ w ∈ R, digitsOf π y j.rev.val≠digitsOf π w j.rev.val ∧
      digitsOf ρ y k.rev.val≠digitsOf ρ w k.rev.val := by
  obtain ⟨b,c,vb,vc,h⟩ := diag
  have n : ((Q i).card:ℤ)≠0 := Int.natCast_ne_zero.mpr (card_pos.mpr (t.partition.sat i).nt).ne'
  have val (u s) (e : b u=c s) : panel t i x z u s≠0 := by
    rw [scale,h,if_pos e]
    exact mul_ne_zero n (by split <;> norm_num)
  have lp : ∃ y ∈ R, ∃ w ∈ R, digitsOf π y j.rev.val≠digitsOf π w j.rev.val := by
    by_contra! same
    obtain ⟨u,u',d,g⟩ := repeat_bool hp b
    obtain ⟨s,hs⟩ := onto_bool vc (b u)
    exact large.not_gt (v.below_p red fixed sub same d (val u s hs.symm)
      (by rw [scale,scale,h,h,g]))
  have lq : ∃ y ∈ R, ∃ w ∈ R, digitsOf ρ y k.rev.val≠digitsOf ρ w k.rev.val := by
    by_contra! same
    obtain ⟨s,s',d,g⟩ := repeat_bool hq c
    obtain ⟨u,hu⟩ := onto_bool vb (c s)
    exact large.not_gt (v.below_q red fixed sub same d (val u s hu)
      (by rw [scale,scale,h,h,g]))
  obtain ⟨a,ha,b,hb,d⟩ := lp
  obtain ⟨c,hc,e,he,g⟩ := lq
  exact cross_pair (fun x => digitsOf π x j.rev.val) (fun x => digitsOf ρ x k.rev.val)
    a b c e ha hb hc he d g

end OrderFour.Advance
