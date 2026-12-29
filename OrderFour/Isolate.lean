import OrderFour.OpenHalf
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {a' b' : ZMod N}

variable {S V : Finset (ZMod N)} {eq : N=4*M}

/-- A sign contrast on the outside rows. -/
def score (e : Bool) (M : ℕ) (a b x : ZMod N) :=
  colourSign M e x a * colourSign M e x b

theorem score_values (M : ℕ) (e : Bool) (x a b : ZMod N) :
    score e M a b x=1 ∨ score e M a b x= -1 := by
  unfold score colourSign
  split_ifs <;> norm_num

theorem flat_score (eq : N=4*M) (e : Bool) (a b : ZMod N)
    (same : colour eq x=colour eq z) : score e M a b x=score e M a b z := by
  unfold score
  rw [same_sign eq e same a,same_sign eq e same b]

theorem split_score (eq : N=4*M) (odd : Odd M)
    (big : 2<(palette eq T).card) (diff : colour eq x≠colour eq z) (e : Bool) :
    ∃ a ∈ T, ∃ b ∈ T, score e M a b x≠score e M a b z := by
  obtain ⟨a,ha,b,hb,d⟩ := test_variation eq odd e big diff
  have sw (x y : ZMod N) : colourSign M e x y=colourSign M e y x := by
    have h : vertical M e x y=vertical M e y x := by
      unfold vertical shearPhase;rw [mul_comm x,mul_comm (lowBit x)]
    unfold colourSign
    split_ifs <;> first | rfl | grind
  refine ⟨a,ha,b,hb,fun k => d ?_⟩
  rw [contrast,contrast,sw a x,sw a z,sw b x,sw b z]
  exact k

omit [NeZero N] in
theorem few_outside (eq : N=4*M)
    (away : ∀ z ∈ S, colour eq z≠colour eq x) :
    (palette eq S).card < 4 := by
  have le : palette eq S ⊂ univ := by
    refine ⟨subset_univ _,fun h => ?_⟩
    obtain ⟨z,m,e⟩ := mem_image.mp (h (mem_univ (colour eq x)))
    exact away z m e
  simpa only [card_univ,ZMod.card] using card_lt_card le

omit [NeZero N] in
theorem isolate (eq : N=4*M) (small : (palette eq S).card<4) (h : ZMod N → ℤ)
    (flat : ∀ {x z}, colour eq x=colour eq z → h x=h z)
    (hx : x ∈ S) (hz : z ∈ S) (d : h x≠h z) :
    ∃ a ∈ S, ∀ u ∈ S, h u=h a → colour eq u=colour eq a := by
  by_contra! fail
  obtain ⟨u,hu,ex,dx⟩ := fail x hx
  obtain ⟨v,hv,ez,dz⟩ := fail z hz
  have n1 : colour eq x≠colour eq z := fun e => d (flat e)
  have n2 : colour eq x≠colour eq v := fun e => d ((flat e).trans ez)
  have n3 : colour eq u≠colour eq z := fun e => d (ex.symm.trans (flat e))
  have n4 : colour eq u≠colour eq v := fun e => d (ex.symm.trans ((flat e).trans ez))
  have cover : univ ⊆ palette eq S := by
    intro r _
    rcases four_all _ _ _ _ r dx.symm n1 n2 n3 n4 dz.symm with rfl|rfl|rfl|rfl
    · exact mem_image_of_mem _ hx
    · exact mem_image_of_mem _ hu
    · exact mem_image_of_mem _ hz
    · exact mem_image_of_mem _ hv
  have le := card_le_card cover
  rw [card_univ,ZMod.card] at le
  omega

end OrderFour.Advance
