import OrderFour.FilterLine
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

def Tracked (F : ZMod N → ZMod N → ℂ) (α : ZMod N → Atoms.Stream p)
    (β : ZMod N → Atoms.Stream q) (m : Multiset (Box N a b)) :=
  ∀ z ∈ m, z.tracked F α β

def Preserves (A B : Finset (ZMod N)) (F : ZMod N → ZMod N → ℂ)
    (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    (m n : Multiset (Box N a b)) :=
  Tracked F α β m → Tracked F α β n ∧ ∀ τ σ,
    Run A B F (m.map (Box.filter α β τ σ)) (n.map (Box.filter α β τ σ))

variable {m n l : Multiset (Box N a b)}

omit [NeZero N] in
theorem Tracked.batch_iff {ι : Type} [Fintype ι] (f : ι → Box N a b) :
    Tracked F α β (batch f) ↔ ∀ i, (f i).tracked F α β := by
  constructor
  · exact fun h i => h _ (Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  · intro h x hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    exact h i

omit [NeZero N] in
theorem Tracked.two {I J : Box N a b} :
    Tracked F α β {I,J} ↔ I.tracked F α β ∧ J.tracked F α β := by
  change Tracked F α β (I ::ₘ {J}) ↔ _
  simp [Tracked]

theorem Preserves.id (A B : Finset (ZMod N)) (F : ZMod N → ZMod N → ℂ)
    (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    (m : Multiset (Box N a b)) : Preserves A B F α β m m :=
  fun old => ⟨old,fun _ _ => .unchanged _⟩

theorem Preserves.trans (h : Preserves A B F α β m n) (k : Preserves A B F α β n l) :
    Preserves A B F α β m l := by
  intro old
  obtain ⟨a,r⟩ := h old
  obtain ⟨b,s⟩ := k a
  exact ⟨b,fun τ σ => (r τ σ).trans (s τ σ)⟩

theorem Preserves.add (h : Preserves A B F α β m n) (l : Multiset (Box N a b)) :
    Preserves A B F α β (m+l) (n+l) := by
  intro old
  obtain ⟨t,r⟩ := h (fun z hz => old z (Multiset.mem_add.mpr (Or.inl hz)))
  constructor
  · intro z hz
    exact (Multiset.mem_add.mp hz).elim (t z)
      (fun g => old z (Multiset.mem_add.mpr (Or.inr g)))
  · intro τ σ
    rw [Multiset.map_add,Multiset.map_add]
    exact (r τ σ).disjoint

theorem Preserves.skip (sub : D ⊆ W) (fix : R ⊆ D) (u v : ℕ) :
    Preserves A B F α β {box W R T H G u v} {box D R T H G u v} := by
  intro old
  have t : Track F W R T α β H G u v := old _ (Multiset.mem_singleton_self _)
  constructor
  · intro z hz
    rw [Multiset.mem_singleton.mp hz]
    have t' := t.skip sub
    rw [inter_eq_right.mpr fix] at t'
    exact t'
  · intro τ σ
    rw [Multiset.map_singleton,Multiset.map_singleton]
    exact .unchanged _

theorem Preserves.line {j : Fin a} (t : Line F α D R T j)
    (fresh : ∀ x ∈ R, ∀ y ∈ T, j ∉ H x y)
    (fp : Frozen α R T H) (fq : Frozen β R T G) (u v : ℕ) :
    Preserves A B F α β (t.input H G u v) (t.output H G u v) := by
  intro old
  have step : ∀ i, Track F D R (t.parts i) α β H G u v :=
    (Tracked.batch_iff _).mp old
  exact ⟨(Tracked.batch_iff _).mpr (t.tracked fresh step),fun τ σ => t.run step fp fq τ σ A B⟩

def Box.swap (z : Box N a b) : Box N b a :=
  ⟨z.parent,z.rows,z.cols,z.r,z.l,z.v,z.u⟩

theorem Box.filter_swap (z : Box N a b) :
    (z.swap.filter β α σ τ) = (z.filter α β τ σ) := by
  have eq : (z.swap.filter β α σ τ).live = (z.filter α β τ σ).live := by
    ext y
    rw [Box.mem,Box.mem]
    dsimp only [Box.swap,Box.pass]
    exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => and_comm
  have c := Nat.mul_comm (q^z.v) (p^z.u)
  change Packet.mk z.rows _ (q^z.v*p^z.u) = Packet.mk z.rows _ (p^z.u*q^z.v)
  rw [c]
  exact congrArg (fun m => Packet.mk z.rows m (p^z.u*q^z.v)) eq

theorem Preserves.swap (h : Preserves A B F β α (m.map Box.swap) (n.map Box.swap)) :
    Preserves A B F α β m n := by
  intro old
  obtain ⟨r,f⟩ := h (by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    exact Track.symm (old y hy))
  constructor
  · intro x hx
    exact Track.symm (r x.swap (Multiset.mem_map.mpr ⟨x,hx,rfl⟩))
  · intro τ σ
    have g := f σ τ
    have eq : Box.filter β α σ τ ∘ (Box.swap : Box N a b → Box N b a) = Box.filter α β τ σ :=
      funext fun z => z.filter_swap
    rwa [Multiset.map_map,Multiset.map_map,eq] at g

end OrderFour.History
