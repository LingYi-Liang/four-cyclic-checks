import OrderFour.SignStep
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

/-- A marked path with its events in chronological order.
The final masks are fixed for the whole path. -/
inductive Tape (M : ℕ) (A B : Finset (ZMod N)) (e : Bool)
    (π : ZMod N →+* ZMod (p^a)) (ρ : ZMod N →+* ZMod (q^b))
    (H : Marks N a) (G : Marks N b) :
    Finset (Place N) → Finset (Place N) → Log p q a b M A B e → Prop
  | nil (S : Finset (Place N)) : Tape M A B e π ρ H G S S []
  | cons {S U V Z : Finset (Place N)} {R T : Finset (ZMod N)}
      {L K : Log p q a b M A B e}
      (doOne : Signed M A B e π ρ H G R T U V L) (sub : U ⊆ S)
      (tail : Tape M A B e π ρ H G (V ∪ (S \ U)) Z K) :
      Tape M A B e π ρ H G S Z (L++K)

variable (t : Tape M A B e π ρ H G S Z L)
include t

theorem Tape.bare : Journey M A B e π ρ S Z := by
  induction t with
  | nil => exact .start
  | cons one sub _ ih => exact Journey.trans (.more .start one.action sub) ih

theorem Tape.append (u : Tape M A B e π ρ H G Z U K) :
    Tape M A B e π ρ H G S U (L++K) := by
  induction t with
  | nil => exact u
  | cons one sub _ ih =>
    rw [List.append_assoc]
    exact .cons one sub (ih u)

include env in
theorem Tape.transfer (same : Agree H G H' G' Z) :
    Agree H G H' G' S ∧ Tape M A B e π ρ H' G' S Z L := by
  induction t with
  | nil => exact ⟨same,.nil _⟩
  | cons one sub _ ih =>
    obtain ⟨before,tail⟩ := ih same
    obtain ⟨top,st⟩ := one.transfer env (before.restrict subset_union_left)
    have bottom := top.both (before.restrict subset_union_right)
    rw [union_sdiff_of_subset sub] at bottom
    exact ⟨bottom,.cons st sub tail⟩

omit t

theorem Signed.tape (st : Signed M A B e π ρ H G R T U V L) (sub : U ⊆ S) :
    Tape M A B e π ρ H G S (V ∪ (S \ U)) L := by
  simpa only [List.append_nil] using (Tape.cons st sub (.nil _))

include env in
theorem Journey.annotate (start : Stage p q a b A B e S)
    (path : Journey M A B e π ρ S Z) : ∃ H G L, Tape M A B e π ρ H G S Z L := by
  induction path with
  | start => exact ⟨fun _ _ => ∅,fun _ _ => ∅,[],.nil _⟩
  | more prev st sub ih =>
    obtain ⟨H,G,L,t⟩ := ih
    obtain ⟨H',G',K,same,signed⟩ := st.sign env (prev.valid env start) sub H G
    exact ⟨H',G',L++K,(t.transfer env same).2.append (signed.tape sub)⟩

end OrderFour.Process
