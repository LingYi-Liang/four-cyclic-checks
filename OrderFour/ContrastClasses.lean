import OrderFour.CrossedClasses
import OrderFour.DoubleWindow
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
variable [Fintype ι] {u : Fin p} {s : Fin q}
open Changes
variable (g : ManyColours t i)

def polarity (e : Bool) (M : ℕ) (y w x : ZMod N) : Bool := decide (score e M y w x=1)

omit [NeZero p] [NeZero q] [Fintype ι] in
theorem polarity_eq :
    polarity e M y w x=polarity e M y w z ↔ contrast M e x z y=contrast M e x z w := by
  rw [compare_sign]
  change decide (score e M y w x=1)=decide (score e M y w z=1) ↔
    score e M y w x=score e M y w z
  rw [decide_eq_decide]
  have := score_values M e x y w
  have := score_values M e z y w
  omega

omit [NeZero p] [NeZero q] [Fintype ι] in
theorem polarity_sides (eq : N=4*M) (odd : Odd M) (many : 2<(palette eq D).card)
    {d : ZMod N → Fin p} (balanced : Balanced D d)
    (variation : EqualCounts D d (score e M y w)) (diff : colour eq y≠colour eq w) :
    (∀ b, Balanced (side D (polarity e M y w) b) d) ∧
    ∀ b, (side D (polarity e M y w) b).Nonempty := by
  have cls := weighted_split (score e M y w) (fun _ => score_values _ _ _ _ _) d balanced variation
  obtain ⟨x,hx,z,hz,h⟩ := test_variation eq odd e many diff
  have ne : polarity e M y w x≠polarity e M y w z := mt polarity_eq.mp h
  constructor
  · rintro (_|_)
    · simpa [side,polarity] using cls.2
    simpa [side,polarity] using cls.1
  intro b
  by_cases k : polarity e M y w x=b
  · exact ⟨x,mem_filter.mpr ⟨hx,k⟩⟩
  exact ⟨z,mem_filter.mpr ⟨hz,by
    revert ne k;generalize polarity e M y w x = i;generalize polarity e M y w z = j
    cases i <;> cases j <;> cases b <;> decide⟩⟩

omit [NeZero p] [NeZero q] [Fintype ι] [NeZero N] in
theorem parallel_signs {I J : Type} (C : I → J → ℤ) (add : Additive C)
    (values : ∀ u s, C u s=1 ∨ C u s= -1) : Parallel C := by
  rcases add.sign (fun u s => by have := values u s;omega) with a|⟨r,s,⟨x,y,n⟩,vary,f⟩
  · exact a
  by_cases eq : ∀ j, r x=s j
  · obtain ⟨j,k,_⟩ := vary
    have := f y j
    rw [if_neg (show r y≠s j from fun e => n ((eq j).trans e.symm))] at this
    have := values y j
    omega
  push Not at eq
  obtain ⟨j,hj⟩ := eq
  have := f x j
  rw [if_neg hj] at this
  have := values x j
  omega

end OrderFour.Advance
