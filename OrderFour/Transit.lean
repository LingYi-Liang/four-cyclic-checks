import OrderFour.LastGrid
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
open scoped Classical
variable {N M : ℕ} [NeZero N] {A B : Finset (ZMod N)} {e : Bool}
variable {c d : Change M A B e} {x y : ZMod N}

def Change.rowBefore (c : Change M A B e) (x : ZMod N) :=
  if c.split then c.rows else half c.rows c.rg (c.rg x)

def Change.rowAfter (c : Change M A B e) (x : ZMod N) :=
  if c.split then half c.rows c.rg (c.rg x) else c.rows

def Change.colBefore (c : Change M A B e) (y : ZMod N) :=
  if c.split then half c.cols c.cg (c.cg y) else c.cols

def Change.colAfter (c : Change M A B e) (y : ZMod N) :=
  if c.split then c.cols else half c.cols c.cg (c.cg y)

/-- The two odd steps are a restriction on rows and its reverse
on columns. A skip has multiplier one. A complete line multiplies
the column count by one odd prime. -/
structure Transit {N : ℕ} (D W R T D' W' R' T' : Finset (ZMod N)) : Prop where
  smaller : D' ⊆ D
  larger : W ⊆ W'
  rows : D' ∩ R=R'
  cols : W ∩ T'=T
  size : ∃ k, Odd k ∧ T'.card=k*T.card

variable {D W R T D' W' R' T' D'' W'' R'' T'' : Finset (ZMod N)}

omit [NeZero N] in
theorem Transit.id (r : R ⊆ D) (t : T ⊆ W) : Transit D W R T D W R T :=
  ⟨Subset.rfl,Subset.rfl,inter_eq_right.mpr r,inter_eq_right.mpr t,1,odd_one,
    (one_mul _).symm⟩

omit [NeZero N] in
theorem Transit.trans (a : Transit D W R T D' W' R' T')
    (b : Transit D' W' R' T' D'' W'' R'' T'') : Transit D W R T D'' W'' R'' T'' := by
  refine ⟨b.smaller.trans a.smaller,a.larger.trans b.larger,?_,?_,?_⟩
  · rw [← b.rows,← a.rows,← inter_assoc,inter_eq_left.mpr b.smaller]
  · rw [← a.cols,← b.cols,← inter_assoc,inter_eq_left.mpr a.larger]
  obtain ⟨i,hi,ei⟩ := a.size
  obtain ⟨j,hj,ej⟩ := b.size
  exact ⟨j*i,hj.mul hi,by rw [ej,ei,mul_assoc]⟩

def Between (x y : ZMod N) (c d : Change M A B e) :=
  Transit c.rows c.cols (c.rowAfter x) (c.colAfter y)
    d.rows d.cols (d.rowBefore x) (d.colBefore y)

theorem Change.half_odd (c : Change M A B e) (two : B.card%4=2) (i : Bool) :
    Odd (half c.cols c.cg i).card := (Nat.odd_mul.mp (c.gate.odd two false i)).2

theorem Change.full_even (c : Change M A B e) (sp : Spectral A B) (eq : N=4*M) :
    ¬ Odd c.cols.card := by
  have k := (c.gate.reverse sp eq).equal_card false
  rw [Nat.odd_iff];omega

theorem Change.before_odd (c : Change M A B e) (sp : Spectral A B) (eq : N=4*M)
    (two : B.card%4=2) (y : ZMod N) : Odd (c.colBefore y).card ↔ c.split=true := by
  unfold colBefore
  cases c.split <;> simp [c.full_even sp eq,c.half_odd two]

theorem Change.after_odd (c : Change M A B e) (sp : Spectral A B) (eq : N=4*M)
    (two : B.card%4=2) (y : ZMod N) : Odd (c.colAfter y).card ↔ c.split=false := by
  unfold colAfter
  cases c.split <;> simp [c.full_even sp eq,c.half_odd two]

theorem Between.flip (h : Between x y c d) (sp : Spectral A B) (eq : N=4*M)
    (two : B.card%4=2) : d.split=(!c.split) := by
  obtain ⟨k,odd,f⟩ := h.size
  have a := d.before_odd sp eq two y
  rw [f,Nat.odd_mul,and_iff_right odd,c.after_odd sp eq two] at a
  cases hc : c.split <;> cases hd : d.split <;> simp_all

omit [NeZero N] in
theorem sees {r s : ZMod N → Bool} (h : D ∩ half W r (r x)=half D s (s x))
    (yes : x ∈ D) (no : (half D s (!(s x))).Nonempty) (sub : D ⊆ W) :
    MeetsBoth D r := by
  obtain ⟨z,hz⟩ := no
  obtain ⟨hz,k⟩ := mem_filter.mp hz
  refine ⟨x,yes,z,hz,fun t => ?_⟩
  have a : z ∈ D ∩ half W r (r x) := mem_inter.mpr ⟨hz,mem_filter.mpr ⟨sub hz,t.symm⟩⟩
  rw [h] at a
  have same := (mem_filter.mp a).2
  simp [same] at k

theorem Between.next (h : Between x y c d) (sp : Spectral A B) (eq : N=4*M)
    (two : B.card%4=2) (u : c.atCell x y) (v : d.atCell x y) : Next c d := by
  refine ⟨h.smaller,h.larger,?_⟩
  have f := h.flip sp eq two
  cases hc : c.split
  · right
    have law := h.cols
    simp only [Change.colAfter,Change.colBefore,f,hc,Bool.not_false,if_true,
      Bool.false_eq_true,if_false] at law
    exact sees law u.2 (c.gate.cols _).nt h.larger
  · left
    have law := h.rows
    simp only [Change.rowAfter,Change.rowBefore,f,hc,Bool.not_true,if_true,
      Bool.false_eq_true,if_false] at law
    exact sees law v.1 (d.gate.rows _).nr h.smaller

end OrderFour.Changes
