import OrderFour.VisibleChange
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}


variable (t : Interior M A B D e P Q f π ρ j k)






variable {t}

variable [Fintype ι] {u : Fin p} {s : Fin q} (c : Corners t i u s)



open Changes

variable (g : ManyColours t i)

/-- Remaining local alternatives, expressed at physical labels
in the given partition. The exceptional line is a ternary one. -/
inductive Case (t : Interior M A B D e P Q f π ρ j k) (i : ι) (g : ManyColours t i) : Prop
  | opposite (a : Fin p) (b : Fin q) (l : g.row a≠g.row 0) (r : g.col b≠g.col 0)
  | three (h : Fin p → ι) (run : ColumnRun t i 0 h) (distinct : ThreeDistinct t h)
  | left (h : Fin p → ι) (run : ColumnRun t i 0 h)
      (counts : Balanced D (fun x => digitsOf π x j.rev.val)) (v w : Fin p)
      (diff : colour t.eq (f (h v))≠colour t.eq (f (h w)))
      (seen : Visible t (f (h v)) (f (h w)))
  | right (h : Fin q → ι) (run : RowRun t i 0 h)
      (counts : Balanced D (fun x => digitsOf ρ x k.rev.val)) (v w : Fin q)
      (diff : colour t.eq (f (h v))≠colour t.eq (f (h w)))
      (seen : Visible t (f (h v)) (f (h w)))

omit [Fintype ι] in
theorem ManyColours.cases (pr : Primes p q) : Move M A B D e P Q i π ρ j k ∨ Case t i g := by
  by_cases l : ∀ x, g.row x=g.row 0
  · choose h gh ph key using fun u => g.point u 0 ((l u).trans g.home)
    have run : ColumnRun t i 0 h := fun u => ⟨gh u,ph u,key u⟩
    by_cases same : ∀ u v, colour t.eq (f (h u))=colour t.eq (f (h v))
    · exact Or.inl (g.constant_p run same)
    push Not at same
    obtain ⟨u,v,diff⟩ := same
    rcases g.horizontal pr run with first|⟨balanced,wit⟩
    · exact Or.inr (.three h run first)
    exact Or.inr (.left h run balanced u v diff (wit u v diff))
  by_cases r : ∀ y, g.col y=g.col 0
  · choose h gh ph key using fun v => g.point 0 v (g.home.trans (r v).symm)
    have run : RowRun t i 0 h := fun v => ⟨gh v,ph v,key v⟩
    by_cases same : ∀ u v, colour t.eq (f (h u))=colour t.eq (f (h v))
    · exact Or.inl (g.constant_q run same)
    push Not at same
    obtain ⟨u,v,diff⟩ := same
    obtain ⟨b,wit⟩ := g.vertical pr run
    exact Or.inr (.right h run b u v diff (wit u v diff))
  push Not at l r
  obtain ⟨a,ha⟩ := l
  obtain ⟨b,hb⟩ := r
  exact Or.inr (.opposite a b ha hb)

theorem Interior.reached_cases (pr : Primes p q) (gi : sameGroup t.dep j k D i)
    (α : ZMod N → Atoms.Stream p) (β : ZMod N → Atoms.Stream q)
    {n : Multiset (Box N a b)}
    (path : Program M A B e α β (source A B a b) n)
    (rows : ∀ m, ∃ b ∈ n, b.rows=P m) :
    Candidate t ∨ ∃ m, ∃ data : ManyColours t m, Case t m data := by
  rcases t.reached_frontier pr gi α β path rows with move|⟨m,⟨data⟩⟩
  · exact Or.inl move
  rcases data.cases pr with left|right
  · exact Or.inl (Or.inr ⟨m,data.group,Or.inl (Or.inl left)⟩)
  exact Or.inr ⟨m,data,right⟩

end OrderFour.Advance
