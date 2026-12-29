import OrderFour.Completion
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool} {J : ZMod N → ZMod N → Prop}

variable {p q a b u v : ℕ}
variable {α : ZMod N → Atoms.Stream p} {β : ZMod N → Atoms.Stream q}
variable {L L' : ZMod N → Finset (Fin a)} {S S' : ZMod N → Finset (Fin b)}

variable {H H' : ZMod N → ZMod N → Finset (Fin a)}
variable {G G' : ZMod N → ZMod N → Finset (Fin b)}

open Filtering Histories Atoms
open scoped Classical
variable {τ : Perms p} {σ : Perms q}


def Box.width (p q : ℕ) (z : Box N a b) :=
  z.cols.card=p^z.u*q^z.v ∨ z.cols.card=2*(p^z.u*q^z.v)

def Width (p q : ℕ) (m : Multiset (Box N a b)) :=
  ∀ z ∈ m, z.width p q

variable {m n : Multiset (Box N a b)}

omit [NeZero N] in
theorem width_swap : Width q p (m.map Box.swap) ↔ Width p q m := by
  constructor
  · intro h z hz
    simpa only [Box.width,Box.swap,mul_comm (q^z.v)] using
      h z.swap (Multiset.mem_map.mpr ⟨z,hz,rfl⟩)
  · intro h z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    simpa only [Box.width,Box.swap,mul_comm (q^x.v)] using h x hx

omit [NeZero N] in
theorem Line.width_step {j : Fin a} (line : Line F α D R T j)
    (full : ∀ i, T.card=p*(line.parts i).card) (pos : 0<p)
    (old : Width p q (line.input H G u v)) : Width p q (line.output H G u v) := by
  let i : Fin p := ⟨0,pos⟩
  have h : (line.parts i).card=p^u*q^v ∨ (line.parts i).card=2*(p^u*q^v) :=
    old _ (Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  intro z hz
  unfold Line.output batch at hz
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hz
  change T.card=p^(u+1)*q^v ∨ T.card=2*(p^(u+1)*q^v)
  rw [full i,pow_succ']
  rcases h with r|r
  · left;rw [r,mul_assoc]
  · right;rw [r];ring

omit [NeZero N] in
theorem width_half (n : ℕ) (hw : W.card=n) : Width p q (onRows D W r H G u v) ↔
    n=p^u*q^v ∨ n=2*(p^u*q^v) := by
  subst n
  change Width p q (_ ::ₘ {_}) ↔ _
  simp [Width,Box.width,box]

omit [NeZero N] in
theorem width_both : Width p q (onCols D W t H G u v) ↔
    ∀ i, (half W t i).card=p^u*q^v ∨ (half W t i).card=2*(p^u*q^v) := by
  change Width p q (_ ::ₘ {_}) ↔ _
  simp [Width,Box.width,box,Bool.forall_bool]

theorem odd_half (gate : Switch M A B e D W r t) (two : B.card%4=2) (i) :
    Odd (half W t i).card := by
  have odd := gate.odd two false i
  exact (Nat.odd_mul.mp odd).2

theorem width_one (gate : Switch M A B e D W r t) (two : B.card%4=2)
    (hw : Width p q (onCols D W t H G u v)) (i) : (half W t i).card=p^u*q^v := by
  have odd := odd_half gate two i
  have t := width_both.mp hw i
  rw [Nat.odd_iff] at odd
  omega

theorem Program.width (hp : 0<p) (hq : 0<q) (eq : N=4*M) (sp : Spectral A B)
    (two : B.card%4=2) (g : Program M A B e α β m n) :
    Width p q m → Width p q n := by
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
    intro old
    apply (width_half _ rfl).mpr
    exact Or.inr (((gate.reverse sp eq).equal_card false).trans
      (congrArg (2*·) (width_one gate two old false)))
  | undo gate _ _ width =>
    intro _
    refine width_both.mpr fun i => Or.inl ?_
    apply Nat.mul_left_cancel (by decide : 0<2)
    rw [← (gate.reverse sp eq).equal_card,width,Nat.mul_assoc]
  | left line whole _ _ _ => exact line.width_step whole hp
  | right line whole _ _ _ before after =>
    intro old
    have h := width_swap.mpr old
    apply width_swap.mp
    rw [before] at h
    rw [after]
    exact line.width_step whole hq h

omit [NeZero N] in
theorem source_width (p q : ℕ) : Width p q (source A B a b) := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
  left
  simp [box]

end OrderFour.History
