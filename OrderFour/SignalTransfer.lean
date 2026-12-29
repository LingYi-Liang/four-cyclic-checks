import OrderFour.AtStage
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

omit [NeZero p] [NeZero q] [NeZero N] in
theorem SameBelow.le (h : SameBelow H H' r R T) (l : u≤r) :
    SameBelow H H' u R T :=
  fun x hx y hy i t => h x hx y hy i (t.trans_le l)

omit [NeZero p] [NeZero q] in
theorem copy_agree (s0 : SectionAt p q a b A B e R T U)
    (s1 : SectionAt p q a b A B e R T V)
    (low : AtLevel U r s) (high : AtLevel V r s) (after : Agree H G H' G' V) :
    Agree H G H' G' U := by
  obtain ⟨a,b⟩ := s1.read high after
  exact s0.write low a b

omit [NeZero p] [NeZero q] in
theorem copy_first (s0 : SectionAt p q a b A B e R T U)
    (s1 : SectionAt p q a b A B e R T V)
    (low : AtLevel U r s) (high : AtLevel V (r+1) s)
    (after : Agree H G H' G' V) :
    Agree H G H' G' U ∧ SameBelow H H' (r+1) R T := by
  obtain ⟨a,b⟩ := s1.read high after
  exact ⟨s0.write low (a.le (Nat.le_succ _)) b,a⟩

omit [NeZero p] [NeZero q] in
theorem copy_second (s0 : SectionAt p q a b A B e R T U)
    (s1 : SectionAt p q a b A B e R T V)
    (low : AtLevel U r s) (high : AtLevel V r (s+1))
    (after : Agree H G H' G' V) :
    Agree H G H' G' U ∧ SameBelow G G' (s+1) R T := by
  obtain ⟨a,b⟩ := s1.read high after
  exact ⟨s0.write low a (b.le (Nat.le_succ _)),b⟩

include env in
theorem Signed.transfer (act : Signed M A B e π ρ H G R T U V L)
    (after : Agree H G H' G' V) :
    Agree H G H' G' U ∧ Signed M A B e π ρ H' G' R T U V L := by
  obtain ⟨s0,s1⟩ := act.action.sections env
  cases act with
  | @skipL x y h off =>
    obtain ⟨a,b⟩ := copy_first s0 s1 (.one _) (by rw [← h.one,← h.same];exact .one _) after
    exact ⟨a,.skipL h (off.transfer b)⟩
  | @skipR x y h off =>
    have lift : AtLevel {y.swap} x.row.r (x.row.l+1) := by rw [← h.one,← h.same];exact .one _
    obtain ⟨a,b⟩ := copy_second s0 s1 (.one _) lift after
    exact ⟨a,.skipR h (off.transfer b)⟩
  | @left _ _ _ _ j s v h on =>
    obtain ⟨a,b⟩ := copy_first (r:=j.rev.val) (s:=s) s0 s1
      (.many _ (fun _ => ⟨rfl,rfl⟩)) (.many _ (fun _ => ⟨rfl,rfl⟩)) after
    exact ⟨a,.left h (on.transfer b)⟩
  | @right _ _ _ _ k s v h on =>
    obtain ⟨a,b⟩ := copy_second (r:=s) (s:=k.rev.val) s0 s1
      (.swap (.many _ (fun _ => ⟨rfl,rfl⟩))) (.swap (.many _ (fun _ => ⟨rfl,rfl⟩))) after
    exact ⟨a,.right h (on.transfer b)⟩
  | @cut _ _ _ _ r s _ _ h =>
    exact ⟨copy_agree (s0:=s0) (s1:=s1) (r:=r) (s:=s)
      (.many _ (fun _ => ⟨rfl,rfl⟩)) (.many _ (fun _ => ⟨rfl,rfl⟩)) after,.cut h⟩
  | @restore _ _ _ _ r s _ _ h =>
    exact ⟨copy_agree (s0:=s0) (s1:=s1) (r:=r) (s:=s)
      (.many _ (fun _ => ⟨rfl,rfl⟩)) (.many _ (fun _ => ⟨rfl,rfl⟩)) after,.restore h⟩

end OrderFour.Process
