import OrderFour.RestoreLine
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Changes
variable {V U S : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

variable {α : ZMod N → Atoms.Stream p} {β : ZMod N → Atoms.Stream q}
variable {H : ZMod N → ZMod N → Finset (Fin a)}
variable {G : ZMod N → ZMod N → Finset (Fin b)}
variable {m n : Multiset (Box N a b)} {u v : ℕ}

def ColourLaw (eq : N=4*M) (m : Multiset (Box N a b)) :=
  ∀ z ∈ m, 2 < (palette eq z.rows).card → 2 ∣ z.rows.card

omit [NeZero N] in
theorem swap_law (eq : N=4*M) : ColourLaw eq (m.map Box.swap) ↔ ColourLaw eq m := by
  constructor
  · exact fun h z hz => h _ (Multiset.mem_map.mpr ⟨z,hz,rfl⟩)
  · intro h z hz
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
    exact h _ hw

omit [NeZero N] in
theorem line_law (eq : N=4*M) {j : Fin a} (line : History.Line F α D R T j)
    (odd : Odd p) (old : ColourLaw eq (line.input H G u v)) :
    ColourLaw eq (line.output H G u v) := by
  intro z hz
  unfold History.Line.output batch at hz
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hz
  intro big
  have le : palette eq (line.deeper k ∩ R) ⊆ palette eq R :=
    image_mono (colour eq) inter_subset_right
  have cap : 2 < (palette eq R).card := lt_of_lt_of_le big (card_le_card le)
  have n : 2 ∣ R.card :=
    old _ (Multiset.mem_map.mpr ⟨k,mem_univ _,rfl⟩) cap
  rw [← line.next k] at n
  exact (Nat.coprime_two_left.mpr odd).dvd_of_dvd_mul_left n

theorem split_law {r s : ZMod N → Bool} (sp : Spectral A B) (eq : N=4*M)
    (odd : Odd M) (gate : Switch M A B e D W r s) (i : Bool) :
    (palette eq (half D r i)).card ≤ 2 := by
  have proper : half D r i ≠ D := by
    intro bad
    have g := gate.equal_card i
    have n := card_pos.mpr (gate.cols false).nr
    rw [bad] at g;omega
  obtain ⟨x,y,h⟩ := proper_colours sp eq odd (gate.rows i) (filter_subset _ _)
    (gate.cols false).rows gate.sub proper
  exact small_palette eq x y h

theorem preserve_colours (sp : Spectral A B) (eq : N=4*M) (odd : Odd M)
    (op : Odd p) (oq : Odd q) (g : Program M A B e α β m n) :
    ColourLaw eq m → ColourLaw eq n := by
  induction g with
  | id => exact fun h => h
  | trans _ _ s t => exact fun h => t (s h)
  | disjoint _ l ih =>
    intro old z hz
    rcases Multiset.mem_add.mp hz with u|u
    · exact ih (fun _ hx => old _ (Multiset.mem_add.mpr (Or.inl hx))) z u
    · exact old z (Multiset.mem_add.mpr (Or.inr u))
  | relabel | skip =>
    intro prev z hz
    rw [Multiset.mem_singleton.mp hz]
    have t := prev _ (Multiset.mem_singleton_self _)
    exact t
  | binary gate _ _ =>
    intro _ z hz
    change z ∈ _ ::ₘ {_} at hz
    rcases Multiset.mem_cons.mp hz with rfl|h
    · exact fun b => (b.not_ge (split_law sp eq odd gate false)).elim
    · rw [Multiset.mem_singleton.mp h]
      exact fun b => (b.not_ge (split_law sp eq odd gate true)).elim
  | undo gate _ _ _ =>
    intro _ z hz
    change z ∈ _ ::ₘ {_} at hz
    rcases Multiset.mem_cons.mp hz with rfl|h
    · exact fun _ => ⟨_,gate.equal_card false⟩
    · rw [Multiset.mem_singleton.mp h]
      exact fun _ => ⟨_,gate.equal_card false⟩
  | left line _ _ _ _ => exact line_law eq line op
  | right line _ _ _ _ before after =>
    intro old
    have rev := (swap_law eq).mpr old
    apply (swap_law eq).mp
    rw [before] at rev
    rw [after]
    exact line_law eq line oq rev

theorem reached_colours (sp : Spectral A B) (eq : N=4*M) (odd : Odd M) (two : B.card%4=2)
    (op : Odd p) (oq : Odd q) (g : Program M A B e α β (source A B a b) n) :
    ColourLaw eq n := by
  apply preserve_colours sp eq odd op oq g
  intro z hz
  unfold source batch at hz
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
  intro _
  change 2 ∣ A.card
  rw [sp.2.1];omega

end OrderFour.Advance
