import OrderFour.Listed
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

def ReadyAt (M p q a b : ℕ) (A B : Finset (ZMod N)) (e : Bool)
    (S : Finset (Place N)) (r s : ℕ) (D T : Finset (ZMod N)) :=
  Listed S r s D T ∨
    ∃ W f g, Gate p q a b M A B D W e f g r s (a-r) (b-s) ∧
      family (rowGate D W f r s (a-r) (b-s)) ⊆ S ∧ ∃ k, T=half W g k

def Preserved (S Z : Finset (Place N)) (T : Finset (ZMod N)) :=
  ∀ i ∈ S, (∃ y ∈ T, y ∈ i.col.pts) → i ∈ Z

omit [NeZero N] [NeZero p] [NeZero q] in
theorem Listed.keep (h : Listed S r s D T) (pos : T.Nonempty) (ok : Preserved S Z T) :
    Listed Z r s D T := by
  obtain ⟨i,hi,a,b,c,d⟩ := h
  obtain ⟨y,hy⟩ := pos
  exact ⟨i,ok _ hi ⟨y,hy,by rw [d];exact hy⟩,a,b,c,d⟩

omit [NeZero p] [NeZero q] in
theorem ReadyAt.keep (h : ReadyAt M p q a b A B e S r s D T)
    (pos : T.Nonempty) (ok : Preserved S Z T) :
    ReadyAt M p q a b A B e Z r s D T := by
  rcases h with m|⟨W,f,g,gate,sub,k,t⟩
  · exact Or.inl (m.keep pos ok)
  refine Or.inr ⟨W,f,g,gate,?_,k,t⟩
  intro l hl
  apply ok _ (sub hl)
  obtain ⟨i,rfl⟩ := mem_family.mp hl
  obtain ⟨y,hy⟩ := pos
  exact ⟨y,hy,(mem_filter.mp (t ▸ hy : y ∈ half W g k)).1⟩

variable (lo : Lowest M A B e π ρ S)
include env lo

theorem Lowest.restore_at (h : ReadyAt M p q a b A B e S j.rev.val s D (part π T j i))
    (pos : (part π T j i).Nonempty) :
    ∃ Z, Lowest M A B e π ρ Z ∧ Listed Z j.rev.val s D (part π T j i) ∧
      ∀ k, k≠i → Preserved S Z (part π T j k) := by
  rcases h with old|⟨W,f,g,gate,sub,k,t⟩
  · exact ⟨S,lo,old,fun _ _ _ h _ => h⟩
  let U := family (rowGate D W f j.rev.val s (a-j.rev.val) (b-s))
  let V := family (colGate D W g j.rev.val s (a-j.rev.val) (b-s))
  have action : Action M A B e π ρ D W U V := .restore gate
  refine ⟨V ∪ (S \ U),lo.keep env action sub gate.level,?_,?_⟩
  · exact ⟨colGate D W g j.rev.val s (a-j.rev.val) (b-s) k,
      mem_union_left _ (in_family _ k),rfl,rfl,rfl,t.symm⟩
  intro n ne m hm hw
  obtain ⟨y,hy,ym⟩ := hw
  apply mem_union_right
  apply mem_sdiff.mpr
  refine ⟨hm,fun bad => ?_⟩
  obtain ⟨l,rfl⟩ := mem_family.mp bad
  obtain ⟨z,hz⟩ := pos
  have zw : z ∈ W := (mem_filter.mp (t ▸ hz : z ∈ half W g k)).1
  have sy : y ∈ W := ym
  have rel := (gate.col.common sy zw).1
  rw [show a-j.rev.val=j.val+1 by rw [Fin.val_rev];omega] at rel
  have eq := ((one_more (π:=π) env.divleft).mp rel).2
  exact ne ((mem_filter.mp hy).2.symm.trans (eq.trans (mem_filter.mp hz).2))

end OrderFour.Process
