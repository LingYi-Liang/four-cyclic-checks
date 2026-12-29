import OrderFour.SignalTransfer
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
variable {H H' : Marks N a} {G G' : Marks N b}
variable {L K J : Log p q a b M A B e}

variable {c : Bool} (stage : Stage p q a b A B e S)
    (src : SectionAt p q a b A B e R T U)

include stage src

omit [NeZero p] [NeZero q] in
theorem set_outside (sub : U ⊆ S) (H : Marks N a) (r : ℕ) (c : Bool)
    (i : Place N) (hi : i ∈ S \ U) :
    SameBelow H (setMark H r c R T) i.row.l i.row.pts i.col.pts := by
  intro x hx y hy j _
  have m := stage.outside src sub hi (x:=x) (y:=y) ⟨hx,hy⟩
  have g : ¬(x ∈ R ∧ y ∈ T ∧ j.val=r) := fun e => m ⟨e.1,e.2.1⟩
  simp only [setMark,mem_filter,mem_univ,true_and,if_neg g]

omit [NeZero p] [NeZero q] in
theorem set_left (sub : U ⊆ S) (H : Marks N a) (G : Marks N b) (c : Bool)
    (level : AtLevel U r s) : Agree H G (setMark H r c R T) G S := by
  have clear : Agree H G (setMark H r c R T) G (S \ U) :=
    fun i h => ⟨set_outside stage src sub _ _ _ i h,same_below_refl _ _ _ _⟩
  have main := src.write level (set_below H r c R T) (same_below_refl G s R T)
  simpa only [union_sdiff_of_subset sub] using main.both clear

omit [NeZero p] [NeZero q] in
theorem set_right (sub : U ⊆ S) (H : Marks N a) (G : Marks N b) (c : Bool)
    (level : AtLevel U r s) : Agree H G H (setMark G s c R T) S := by
  have clear : Agree H G H (setMark G s c R T) (S \ U) := by
    intro i hi
    refine ⟨same_below_refl _ _ _ _,?_⟩
    intro x hx y hy j _
    have m := stage.outside src sub hi (x:=x) (y:=y) ⟨hx,hy⟩
    have g : ¬(x ∈ R ∧ y ∈ T ∧ j.val=s) := fun e => m ⟨e.1,e.2.1⟩
    simp only [setMark,mem_filter,mem_univ,true_and,if_neg g]
  have main := src.write level (same_below_refl H r R T) (set_below G s c R T)
  simpa only [union_sdiff_of_subset sub] using main.both clear

omit src
include env in
theorem Action.sign (act : Action M A B e π ρ R T U V)
    (sub : U ⊆ S) (H : Marks N a) (G : Marks N b) :
    ∃ H' G' L, Agree H G H' G' S ∧ Signed M A B e π ρ H' G' R T U V L := by
  have start := (act.sections env).1
  cases act with
  | @skipL x y h =>
    exact ⟨_,_,_,set_left stage start sub H G false (.one x),.skipL h (set_signal _ _ _ _ _)⟩
  | @skipR x y h =>
    exact ⟨_,_,_,set_right stage start sub H G false (.one x.swap),.skipR h (set_signal _ _ _ _ _)⟩
  | @left _ _ _ _ j s _ h =>
    exact ⟨_,_,_,set_left stage start sub H G true (r:=j.rev.val) (s:=s)
      (.many _ (fun _ => ⟨rfl,rfl⟩)),.left h (set_signal _ _ _ _ _)⟩
  | @right _ _ _ _ k s _ h =>
    exact ⟨_,_,_,set_right stage start sub H G true (r:=s) (s:=k.rev.val)
      (.swap (.many _ (fun _ => ⟨rfl,rfl⟩))),.right h (set_signal _ _ _ _ _)⟩
  | cut h => exact ⟨_,_,_,agree_refl _ _ _,.cut h⟩
  | restore h => exact ⟨_,_,_,agree_refl _ _ _,.restore h⟩

end OrderFour.Process
