import OrderFour.DetectSign
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {a' b' : ZMod N}

/-- On a complete line an actual colour change has a separated
witness unless the line has length three and uses distinct colours. -/
theorem repeated (eq : N=4*M) (odd : Odd M) (large : 2<(palette eq D).card)
    (hp : 2<p) (hpo : Odd p) (d : ZMod N → Fin p) (s : ZMod N → Fin q)
    (hx : x ∈ D) (hz : z ∈ D) (ne : s x≠s z)
    (L : Fin p → ZMod N)
    (signed : ∀ a b, a≠b → EqualCounts D d
      (fun u => colourSign M e u (L a)*colourSign M e u (L b))) :
    (p=3 ∧ Function.Injective (fun a => colour eq (L a))) ∨
      (Balanced D d ∧ ∀ a b, colour eq (L a)≠colour eq (L b) →
        ∃ y ∈ D, ∃ w ∈ D, d y≠d w ∧ s y≠s w ∧
        contrast M e y w (L a)≠contrast M e y w (L b)) := by
  by_cases all : Function.Injective (fun a => colour eq (L a))
  · have bound := Fintype.card_le_of_injective _ all
    rw [Fintype.card_fin,ZMod.card] at bound
    rw [Nat.odd_iff] at hpo
    exact Or.inl ⟨by omega,all⟩
  unfold Function.Injective at all
  push Not at all
  obtain ⟨a,b,same,n⟩ := all
  have plain : Balanced D d := by
    apply equal_plain (signed a b n) one_ne_zero
    intro u _
    have sw (u v : ZMod N) : colourSign M e u v=colourSign M e v u := by
      have h : vertical M e u v=vertical M e v u := by
        unfold vertical shearPhase
        rw [mul_comm u,mul_comm (lowBit u)]
      unfold colourSign
      split_ifs <;> first | rfl | grind
    rw [sw u (L a),sw u (L b),same_sign eq e same,sign_square]
  right
  refine ⟨plain,fun l r diff => ?_⟩
  have lr : l≠r := fun e => diff (by rw [e])
  exact detect eq odd large hp d s hx hz ne plain (signed _ _ lr) diff

end OrderFour.Advance
