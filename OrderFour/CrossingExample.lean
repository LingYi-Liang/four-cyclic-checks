import OrderFour.ProductPaths

/- A regression proof with two genuinely crossing partitions on
2*p*q objects. The first stop chooses the p digit, the second
chooses the q digit. Every common atom has two elements. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Example
open Histories Atoms Finset
variable {p q : ℕ} [NeZero p] [NeZero q]

def letter (j : Fin p) (n : ℕ) : Fin p := if n = 0 then j else 0

def matchesAt (w : Word p) : Finset (Fin p) :=
  univ.filter fun i => w = prefixOf (letter i) w.length

theorem empty_match : matchesAt ([] : Word p) = univ := by
  ext i
  simp [matchesAt,prefixOf]

theorem next_match (w : Word p) (i : Fin p) :
    matchesAt (i::w) = if w=[] then {i} else if i=0 then matchesAt w else ∅ := by
  ext j
  by_cases e : w=[]
  · subst w
    simp [matchesAt,prefixOf,letter,eq_comm]
  · have ne : w.length ≠ 0 := by simpa using e
    by_cases z : i=0 <;> simp [matchesAt,prefixOf,letter,e,ne,z]

def native (p : ℕ) [NeZero p] : Conditional p where
  count := fun w => (matchesAt w).card
  step := by
    intro w
    by_cases eq : w=[]
    · subst w
      left
      intro i
      simp [next_match,empty_match]
    · refine Or.inr ⟨0,fun i => ?_⟩
      by_cases e : i=0 <;> simp [next_match,eq,e,Ne.symm]

def tag (i : Fin p) : Trace p := [(i,true)]

theorem atRoot : Path (native p) 1 [] :=
  .start (by simp [native,empty_match])

theorem atDigit (i : Fin p) : Path (native p) 1 (tag i) := by
  refine .split atRoot (by simp [weight]) ?_ i
  intro j
  simp [native,show (digits ([] : Trace p)) = [] from rfl,next_match,empty_match]

abbrev Grid (p q : ℕ) := (Fin p × Fin q) × Bool
def α (x : Grid p q) := letter x.1.1
def β (x : Grid p q) := letter x.1.2

theorem formula (a : Word p) (b : Word q) :
    (bucket α β a b).card = 2 * (native p).count a * (native q).count b := by
  have eq : bucket α β a b = ((matchesAt a ×ˢ matchesAt b) ×ˢ (univ : Finset Bool)) := by
    ext x
    simp [memBucket,Fits,α,β,matchesAt]
  rw [eq,card_product,card_product,card_univ,Fintype.card_bool]
  change _ = 2 * (matchesAt a).card * (matchesAt b).card
  ring

def left (x : Grid p q) (y : Bool) : Trace p := if y then [] else tag x.1.1
def right (x : Grid p q) (y : Bool) : Trace q := if y then tag x.1.2 else []

def cuts (y : Bool) (x : Grid p q) := bucket α β (digits (left x y)) (digits (right x y))

theorem cut_mem (y : Bool) (x t : Grid p q) :
    t ∈ cuts y x ↔ if y then x.1.2=t.1.2 else x.1.1=t.1.1 := by
  cases y <;> simp [cuts,memBucket,Fits,left,right,tag,digits,prefixOf,α,β,letter]

def crossed (hp : 2 ≤ p) (hq : 4 < q) (cop : Nat.Coprime p q) :
    Model p q 1 1 (cuts (p:=p) (q:=q)) where
  α := α
  β := β
  a := left
  b := right
  H := fun a b => Path (native p) 1 a ∧ Path (native q) 1 b
  data := by
    rw [show (fun (u : Word p) (v : Word q) => (bucket α β u v).card) =
        (fun u v => 2 * (native p).count u * (native q).count v)
        from funext fun u => funext (formula u)]
    exact productReadings _ _ 1 1 hp hq cop (by decide) le_rfl
  reached := by
    intro x y
    cases y
    · exact ⟨atDigit _,atRoot⟩
    · exact ⟨atRoot,atDigit _⟩
  own := by intro x y; simp [cut_mem]
  flat := by
    intro x y z h
    ext t
    cases y <;> simp [cut_mem] at h ⊢ <;> rw [h]
  whole := by intro x y; rfl

theorem two_per_atom (hp : 2 ≤ p) (hq : 4 < q) (cop : Nat.Coprime p q) (x : Grid p q) :
    (Uniform.part cuts x).card = 2 := by
  let e := crossed hp hq cop
  have eq : Uniform.part cuts x = bucket α β (digits (tag x.1.1)) (digits (tag x.1.2)) := by
    ext z
    rw [e.memPart]
    simp [Bool.forall_bool,cut_mem,memBucket,Fits,digits,tag,α,β,letter,prefixOf]
  rw [eq,formula]
  simp [native,tag,digits,next_match]

end OrderFour.Example
