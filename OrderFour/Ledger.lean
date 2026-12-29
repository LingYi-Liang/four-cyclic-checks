import OrderFour.Successive
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool}
open scoped Classical

/-- The signed list is allowed to switch in both directions. -/
inductive Alternates {α : Type*} (s : α → Bool) : List α → Prop
  | last (i) (h : s i=true) : Alternates s [i]
  | more (i j) (l) (a : s i=true) (b : s j=false) (tail : Alternates s l) :
      Alternates s (i::j::l)

theorem Alternates.sum {α : Type*} {s : α → Bool} {l} (h : Alternates s l) :
    (l.map fun i => if s i then (1:ℤ) else -1).sum = 1 := by
  induction h with
  | last i e => simp [e]
  | more i j l a b _ ih => simp [a,b,ih]

theorem along {α : Type*} {R : α → α → Prop} {f : α → Bool}
    (rule : ∀ i j, R i j → f i=f j) {i l} (path : List.IsChain R (i::l)) :
    ∀ j ∈ i::l, f j=f i := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.isChain_cons_cons.mp path
    intro j hj
    rcases List.mem_cons.mp hj with e|t
    · rw [e]
    · exact (ih b _ t).trans (rule i x a).symm

structure Change (M : ℕ) (A B : Finset (ZMod N)) (e : Bool) where
  rows : Finset (ZMod N)
  cols : Finset (ZMod N)
  rg : ZMod N → Bool
  cg : ZMod N → Bool
  split : Bool
  gate : Switch M A B e rows cols rg cg

def Change.high (c : Change M A B e) := decide (ByLow c.cols c.cg)
def Change.atCell (c : Change M A B e) (x y : ZMod N) :=
  x ∈ c.rows ∧ y ∈ c.cols

def Next (c d : Change M A B e) :=
  d.rows ⊆ c.rows ∧ c.cols ⊆ d.cols ∧
    (MeetsBoth d.rows c.rg ∨ MeetsBoth c.cols d.cg)

theorem Next.same (sp : Spectral A B) (eq : N=4*M) (odd : Odd M) (two : B.card%4=2)
    {c d : Change M A B e} (edge : Next c d) : c.high=d.high := by
  unfold Change.high
  rw [decide_eq_decide]
  exact same_direction sp eq odd two c.gate d.gate edge.1 edge.2.1 edge.2.2

/-- Each cell lists exactly the changes traversed by that cell.
Only the first one's type is specified. -/
structure Ledger (M : ℕ) (A B : Finset (ZMod N)) (e : Bool) (f : ↥A → ↥B → Bool) where
  n : ℕ
  step : Fin n → Change M A B e
  path : ∀ x y, ∃ i l,
    (i::l).Nodup ∧
    (∀ j, j ∈ i::l ↔ (step j).atCell x.val y.val) ∧
    Alternates (fun j => (step j).split) (i::l) ∧
    List.IsChain (fun j k => Next (step j) (step k)) (i::l) ∧
    (step i).high=f x y

variable {f : ↥A → ↥B → Bool} (c : Ledger M A B e f)

def Ledger.whereType (b : Bool) := univ.filter fun j => (c.step j).high=b
def Ledger.coef (i : Fin c.n) : ℤ := if (c.step i).split then 1 else -1

theorem Ledger.account (sp : Spectral A B) (eq : N=4*M) (odd : Odd M) (two : B.card%4=2)
    (x : ↥A) (y : ↥B) (b : Bool) :
    (∑ j ∈ c.whereType b, if (c.step j).atCell x.val y.val then c.coef j else 0) =
     if f x y=b then (1:ℤ) else 0 := by
  obtain ⟨i,l,nd,mem,alt,path,head⟩ := c.path x y
  have same (j) (hj : (c.step j).atCell x.val y.val) : (c.step j).high = f x y :=
    (along (f:=fun j => (c.step j).high)
      (fun a b (h : Next (c.step a) (c.step b)) => h.same sp eq odd two) path
      j ((mem j).mpr hj)).trans head
  rw [← sum_filter]
  split
  next hb =>
    have full : (c.whereType b).filter (fun j => (c.step j).atCell x.val y.val) =
        (i::l).toFinset := by
      ext j
      rw [mem_filter,List.mem_toFinset,mem j]
      exact and_iff_right_of_imp fun h => mem_filter.mpr ⟨mem_univ _,(same j h).trans hb⟩
    rw [full,List.sum_toFinset _ nd]
    exact alt.sum
  next hb =>
    apply sum_eq_zero
    intro j hj
    obtain ⟨ht,inc⟩ := mem_filter.mp hj
    exact (hb ((same j inc).symm.trans (mem_filter.mp ht).2)).elim

end OrderFour.Changes
