import OrderFour.CellCounts
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

open Rect Contrast
variable {N M p a b : ℕ} [NeZero N] {A B : Finset (ZMod N)} {d : ZMod N}


variable {n : ℕ} [NeZero n]

variable {D V : Finset (ZMod N)} {eq : N=4*M}
variable {w : Fin 3} {c : Fin 4}

abbrev period (d : ZMod N) := addOrderOf (4 • d)

/-- The two q-children are indexed by false and true. At the
matching ternary letter all three row counts go to a single
ternary residue. At the other letters the ternary residues are
kept apart. No cancellation is required in these data. -/
def AtAnchor (q : ℕ) (eq : N=4*M) (D : Finset (ZMod N)) (d : ZMod N)
    (v : Bool → Counts) (w : Fin 3) (c : Fin 4) (j : Fin 3) : Prop :=
  colour eq d=code c j ∧
  if w=j then
    ∃ line : Bool → ZMod (period d),
      q • (line true-line false)=0 ∧
      (∀ i, population eq D (line i)=fun k => ∑ r, cellCounts (v i) r k) ∧
      ((∃ b, period d=q^b) ∨
       ∃ a b, period d=3^a*q^b ∧ ∃ l : ZMod (period d),
          (3:ℕ) • l=0 ∧ l≠0 ∧ ∀ i, ∀ z ∈ D, (z.val:ZMod (period d))≠line i+l)
  else
    ∃ face : Face 3 q (period d) (Fin 3) Bool,
      ∀ i r, population eq D (face.cell r i)=cellCounts (v i) r

omit [NeZero n] in
theorem AtAnchor.calculate {v : Bool → Counts} {j : Fin 3} (odd : Odd M) (hq : q.Prime)
    (data : AtAnchor q eq D d v w c j) (zero : mask D d=0) (b : Bool) :
    if w=j then ∑ r, entry (delta (v false) (v true)) (code c j) b r=0
    else ∀ i k, entry (delta (v false) (v true)) (code c j) b i =
      entry (delta (v false) (v true)) (code c j) b k := by
  have : NeZero (period d) := ⟨(addOrderOf_pos _).ne'⟩
  obtain ⟨col,face⟩ := data
  split
  next same =>
    rw [if_pos same] at face
    obtain ⟨line,dif,table,e⟩ := face
    have rel : signed D eq b d (line false)=signed D eq b d (line true) := by
      rcases e with ⟨n,sz⟩|⟨a,n,sz,l,p,ne,om⟩
      · exact constant_on_line eq odd zero rfl hq sz _ _ _ dif
      · exact empty_neighbour eq odd zero rfl (by decide : Nat.Prime 3) hq sz
          _ _ _ _ p dif ne (om false) (om true)
    rw [tally_signed,tally_signed,col,table,table,combine_total,combine_total] at rel
    simp only [entry_sub,sum_sub_distrib,rel,sub_self]
  next other =>
    rw [if_neg other] at face
    obtain ⟨g,m⟩ := face
    have comp := g.law (by decide : Nat.Prime 3) hq eq odd zero rfl b
    intro i k
    have rel := two_columns comp false true i k
    simp only [tally_signed,col,m,combine_entry] at rel
    rw [entry_sub,entry_sub];exact rel

omit [NeZero n] in
theorem anchor_zero (sp : Spectral A B)
    (sat : Saturated A B (fun x y => ZMod.stdAddChar (x*y)) D V)
    {y z} (hy : y ∈ B) (hz : z ∈ V) (out : y ∉ V) : mask D (y-z)=0 := by
  have h := sat.outside (actual sp) hz hy out
  unfold mask
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h
  rw [star_char,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]

omit [NeZero n] in
theorem anchor_from_spectrum {v : Bool → Counts} {y} (sp : Spectral A B)
    (odd : Odd M) (hq : q.Prime) (hy : y ∈ B) (child : ∀ j : Fin 3,
      ∃ V, Saturated A B (fun x y => ZMod.stdAddChar (x*y)) D V ∧ y ∉ V ∧
        ∃ z ∈ V, AtAnchor q eq D (y-z) v w c j) :
    Anchor (delta (v false) (v true)) w c := by
  apply Equations.anchor
  intro j b
  obtain ⟨V,sat,out,z,hz,h⟩ := child j
  exact h.calculate odd hq (anchor_zero sp sat hy hz out) b

end OrderFour.Ternary
