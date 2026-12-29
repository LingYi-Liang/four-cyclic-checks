import OrderFour.StageColours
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
variable (l : Least M A B e π ρ S)

abbrev rowsOf (S : Finset (Place N)) (m : ↥S) := m.val.row.pts
abbrev colsOf (S : Finset (Place N)) (m : ↥S) := m.val.col.pts

def Level (r s : ℕ) (m : ↥S) := m.val.row.l=r ∧ m.val.row.r=s

omit [NeZero N] [NeZero p] [NeZero q] in
theorem Level.listed {m : ↥S} (h : Level r s m) : Listed S r s (rowsOf S m) (colsOf S m) :=
  ⟨m.val,m.property,h.1,h.2,rfl,rfl⟩

omit [NeZero N] [NeZero p] [NeZero q] in
theorem Level.exchanged {m : ↥S} (h : Level r s m) :
    Listed (exchange S) s r (rowsOf S m) (colsOf S m) := h.listed.swap

include env l

theorem Least.dynamic {m : ↥S} (h : Level r s m) :
    Dynamic π r (rowsOf S m) ∧ Dynamic ρ s (rowsOf S m) := by
  rw [← h.1,← h.2]
  exact l.toLowest.active env m.property

theorem Least.forbid_gate (parent : Root p q r s A D) (a0 : r≤a) (b0 : s≤b)
    {i j : ↥S} (hi : Level r s i) (hj : Level r s j)
    (i0 : rowsOf S i=D) (j0 : rowsOf S j=D)
    (gate : Switch M A B e D W f g)
    (one : half W g false=colsOf S i) (two : half W g true=colsOf S j) : False := by
  obtain ⟨p0,q0⟩ := l.dynamic env hi
  rw [i0] at p0 q0
  have full := env.gate parent p0 q0 a0 b0 gate
  exact l.no_cut env full (full.find_cols l.stage
    (by rw [one,← i0];exact hi.listed) (by rw [two,← j0];exact hj.listed))

theorem Least.ready {test : ↥S → Prop} (lev : ∀ m, test m → Level r s m)
    (parent : Root p q r s A D) (a0 : r≤a) (b0 : s≤b)
    (px : Dynamic π r D) (qx : Dynamic ρ s D)
    (h : Available M A B D e (rowsOf S) (colsOf S) test T) :
    ReadyAt M p q a b A B e S r s D T := by
  rcases h with ⟨i,h,p,t⟩|⟨i,n,hi,hn,same,f,g,gate,p,t,b,h⟩
  · left;rw [← p,← t];exact (lev _ h).listed
  have full := env.gate parent px qx a0 b0 gate
  exact Or.inr ⟨_,_,_,full,full.find_rows l.stage
    (by rw [p];exact (lev i hi).listed)
    (by rw [t,← same];exact (lev n hn).listed),b,h⟩

omit env l [NeZero p] [NeZero q] in
theorem ReadyAt.swapped (h : ReadyAt M p q a b A B e S r s D T) :
    ReadyAt M q p b a A B e (exchange S) s r D T := by
  rcases h with direct|⟨W,f,g,gate,sub,k,t⟩
  · exact Or.inl direct.swap
  refine Or.inr ⟨W,f,g,gate.exchange,?_,k,t⟩
  have h := (show exchange (family (rowGate D W f r s (a-r) (b-s))) ⊆ exchange S from
    map_subset_map.mpr sub)
  rw [exchange,family_exchange] at h
  exact h

end OrderFour.Process
