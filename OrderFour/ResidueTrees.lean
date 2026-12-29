import OrderFour.TerminalCounts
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




variable {X Y : Type*}

variable [NeZero q]

/-- The q-steps use actual residue counts and actual saturated
rectangles. The raw input has no equalities of signed slopes. -/
structure Forward (q : ℕ) [NeZero q] (eq : N=4*M) (A B D : Finset (ZMod N)) (X : Type*) where
  remaining : X → ℕ
  counts : X → Counts
  columns : X → Columns
  next : X → Fin q → X
  parts : X → Groups q
  last : ∀ x, remaining x=0 → (counts x).h1>0 → (counts x).l1>0 → LastForward eq A B (columns x)
  old : ∀ x, 0<remaining x → parts x 0=columns x
  child : ∀ x, 0<remaining x → ∀ i, columns (next x i)=pool (parts x)
  down : ∀ x, 0<remaining x → ∀ i, remaining (next x i)<remaining x
  data : ∀ x, 0<remaining x → Data eq A B D (counts x) (fun i => counts (next x i)) (parts x)

/-- Residue assignments for the ternary steps. The equal division
of the mass and the propagation of parity are derived internally. -/
structure Backward (q : ℕ) (eq : N=4*M) (A B : Finset (ZMod N)) (Y : Type*) where
  remaining : Y → ℕ
  mass : Y → ℤ
  marked : Y → Prop
  gap : Y → ℤ
  last : ∀ x, remaining x=0 → marked x → mass x≠0 → LastReturn q A B (gap x)
  step : ∀ x, 0<remaining x →
    ∃ (next : Fin 3 → Y) (count : Fin 3 → ℤ),
      (∀ i, remaining (next i)<remaining x) ∧
      mass x=∑ i, mass (next i) ∧
      (marked x → ∃ i, marked (next i)) ∧
      ((∀ i, i≠0 → count i=0) ∨ ChildMass q eq A B (fun i => mass (next i))) ∧
      count 0=gap x ∧
      (∀ i, gap (next i)=∑ j, count j) ∧
      (∀ i j, i≠j → marked (next i) → mass (next j)≠0 → BranchCounts q A B count)

def Forward.tree (t : Forward q eq A B D X) (sp : Spectral A B)
    (h : Primes 3 q) (odd : Odd M) : ForwardTree q X where
  remaining := t.remaining
  counts := t.counts
  columns := t.columns
  next := t.next
  parts := t.parts
  last := fun _ a b c => (t.last _ a b c).constant sp odd
  old := t.old
  child := t.child
  down := t.down
  release := fun _ pos => (t.data _ pos).convert sp h odd

def Backward.tree (t : Backward q eq A B Y) (sp : Spectral A B)
    (h : Primes 3 q) (odd : Odd M) : ReturnTree Y where
  remaining := t.remaining
  mass := t.mass
  marked := t.marked
  gap := t.gap
  last := fun _ a b c => (t.last _ a b c).even sp h.right eq odd
  step := by
    intro x pos
    obtain ⟨next,count,d,tot,m,rel,old,exp,step⟩ := t.step x pos
    refine ⟨next,count,ChildMass q eq A B (fun i => t.mass (next i)),d,tot,m,
      fun w => w.equal sp h.right odd,fun none => rel.resolve_right none,old,exp,?_⟩
    exact fun i j ne a b => (step i j ne a b).parity sp h.right eq odd

omit [NeZero n] in
theorem from_residues (sp : Spectral A B) (h : Primes 3 q) (odd : Odd M)
    (t : Forward q eq A B D X)
    (x : X) (d l m r : ℤ) (pd : 0<d) (pl : 0<l)
    (residue : (3*d+4*l)%4=2) (par : m%2=1)
    (cnt : t.counts x=⟨r,d,d,l,l,l⟩) (columns : t.columns x=labels m)
    (turn : ∀ y, 0<t.remaining y → hasEven (t.parts y) → hasOdd (t.parts y) →
      ∀ i j, ∃ (b : Backward q eq A B Y) (v : Y),
        b.marked v ∧ b.gap v=3*m ∧
          b.mass v=((t.counts (t.next y i)).h0-(t.counts (t.next y i)).l2)-
            ((t.counts (t.next y j)).h0-(t.counts (t.next y j)).l2)) : False := by
  refine obstruction (Y:=Y) (t.tree sp h odd) x d l m r pd pl residue par cnt columns ?_
  intro y pos ev od i j
  obtain ⟨b,v,m,g,u⟩ := turn y pos ev od i j
  exact ⟨b.tree sp h odd,v,m,g,u⟩

end OrderFour.Ternary
