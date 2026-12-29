import OrderFour.Paint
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

omit [NeZero q] in
theorem Root.frozen (h : Root p q r s A D) (dv : p^a ∣ N) (le : r≤a)
    (sub : R ⊆ D) (H : Marks N a) (π : ZMod N →+* ZMod (p^a)) (T : Finset (ZMod N)) :
    Frozen (digitsOf π) R T (before H r) :=
  before_frozen (n:=r) (fun _ hx _ hz => common_prefix π dv le (h.common (sub hx) (sub hz)).1)
    (fun _ _ _ _ _ hi => (mem_filter.mp hi).2)

omit [NeZero q] [NeZero p] in
theorem program_batch {I : Type} [Fintype I] {l m : I → Box N a b}
    {π : ZMod N → Stream p} {ρ : ZMod N → Stream q}
    (h : ∀ i, Program M A B e π ρ {l i} {m i}) :
    Program M A B e π ρ (batch l) (batch m) := by
  suffices all : ∀ S : Finset I, Program M A B e π ρ (S.val.map l) (S.val.map m) from all univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [empty_val,Multiset.map_zero];exact .id _
  | insert i S hi ih =>
    rw [insert_val_of_notMem hi,Multiset.map_cons,Multiset.map_cons,
      ← Multiset.singleton_add,← Multiset.singleton_add]
    apply ((h i).disjoint _).trans
    rw [add_comm {_},add_comm {_}]
    exact ih.disjoint _

omit [NeZero N] [NeZero p] [NeZero q] in
theorem paint_family {I : Type} [Fintype I] {f : I → Place N}
    (inj : Function.Injective f) (p q : ℕ) (H : Marks N a) (G : Marks N b) :
    paint p q H G (family f)=batch (fun i => ink p q H G (f i)) :=
  family_map inj _

omit [NeZero p] [NeZero q] [NeZero N] in
theorem paint_exchange :
    paint p q H G (exchange U)=(paint q p G H U).map Box.swap := by
  rw [paint,exchange,map_val,Multiset.map_map,paint,Multiset.map_map]
  rfl

theorem Bypass.encode {x y : Place N} (h : Bypass p q a b A B e x y)
    (off : Signal H x.row.l false x.row.pts x.col.pts) :
    Program M A B e (digitsOf π) (digitsOf ρ) (paint p q H G {x}) (paint p q H G {y}) := by
  rw [paint_one,paint_one,ink,ink,h.one,h.same,← h.cols,← h.rows]
  refine (Program.skip h.reduce (show x.row.pts ⊆ y.row.parent by rw [h.rows];exact h.dest.rows.inside)).trans ?_
  exact Program.relabel (fun _ hx _ hy => ⟨off.stay hx hy,rfl⟩)

theorem Bypass.encode_right {x y : Place N} (h : Bypass q p b a A B e x y)
    (off : Signal G x.row.l false x.row.pts x.col.pts) :
    Program M A B e (digitsOf π) (digitsOf ρ) (paint p q H G {x.swap}) (paint p q H G {y.swap}) := by
  rw [paint_one,paint_one,ink,ink]
  simp only [Place.swap,Wing.swap,h.one,h.same,← h.cols,← h.rows]
  refine (Program.skip h.reduce (show x.row.pts ⊆ y.row.parent by rw [h.rows];exact h.dest.rows.inside)).trans ?_
  exact Program.relabel (fun _ hx _ hy => ⟨rfl,off.stay hx hy⟩)

end OrderFour.Process
