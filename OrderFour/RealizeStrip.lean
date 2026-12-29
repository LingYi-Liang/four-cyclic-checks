import OrderFour.PrepareStages
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {S U V Z : Finset (Place N)}
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {i : Fin p}
variable {ρ : ZMod N →+* ZMod (q^b)} {k : Fin b}
variable {f g : ZMod N → Bool}
variable (env : Setting p q a b M A B)

variable (lo : Lowest M A B e π ρ S)
include env

theorem realize_choices (band : Band A B D D T M q b e π j)
    (L : Finset (Fin p)) (S : Finset (Place N)) (m : Lowest M A B e π ρ S)
    (choices : ∀ i ∈ L, ReadyAt M p q a b A B e S j.rev.val s D (part π T j i)) :
    ∃ Z, Lowest M A B e π ρ Z ∧
      (∀ i ∈ L, Listed Z j.rev.val s D (part π T j i)) ∧
      ∀ i ∉ L, Preserved S Z (part π T j i) := by
  induction L using Finset.induction_on generalizing S with
  | empty =>
    exact ⟨S,m,by simp,fun _ _ _ h _ => h⟩
  | @insert i L n ih =>
    obtain ⟨V,lo',u,same⟩ := m.restore_at env (choices i (mem_insert_self _ _)) (band.old i).nt
    have tail (k) (hk : k ∈ L) :
        ReadyAt M p q a b A B e V j.rev.val s D (part π T j k) :=
      (choices k (mem_insert_of_mem hk)).keep (band.old k).nt (same k (by rintro rfl;exact n hk))
    obtain ⟨Z,t,proven,keep⟩ := ih _ lo' tail
    refine ⟨Z,t,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|h
      · exact u.keep (band.old _).nt (keep _ n)
      exact proven k h
    intro k no j0 mem touch
    exact keep k (fun h => no (mem_insert_of_mem h)) j0
      (same k (by rintro rfl;exact no (mem_insert_self _ _)) j0 mem touch) touch

include lo in
theorem Lowest.no_prepared (l : Root p q j.rev.val s A D)
    (bs : s≤b) (vary : Dynamic ρ s D) (band : Band A B D D T M q b e π j)
    (choices : ∀ i, ReadyAt M p q a b A B e S j.rev.val s D (part π T j i)) : False := by
  obtain ⟨U,m,each,_⟩ := realize_choices env band univ S lo (fun i _ => choices i)
  exact m.refuse env l bs vary band (fun i => each i (mem_univ _))

end OrderFour.Process
