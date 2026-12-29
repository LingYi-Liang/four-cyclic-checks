import OrderFour.Anchor
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

abbrev Columns := Fin 3 → Fin 4 → ℤ
abbrev Vector := Fin 3 → ℤ
abbrev Groups (q : ℕ) := Fin q → Columns

def E (b : Columns) : Vector := fun i => b i 0-b i 2
def O (b : Columns) : Vector := fun i => b i 1-b i 3
def T (b : Columns) : Vector := fun i => b i 0+b i 2-b i 1-b i 3
def pool (f : Groups q) : Columns := fun i j => ∑ z, f z i j

def slope (v w : Vector) := ∀ i j, v i-v j=w i-w j
def oddGap (v : Vector) := ∃ i j, (v i-v j)%2=1
def changes (v : Vector) := ∃ i j, v i≠v j

structure Live (a : Counts) (b : Columns) : Prop where
  e : oddGap (E b)
  o : oddGap (O b)
  t : a.l2>0 → changes (T b)

def labels (m : ℤ) : Columns :=
  fun i j => if i.val=j.val then m else 0

theorem labels_live (a : Counts) (m : ℤ) (odd : m%2=1) : Live a (labels m) := by
  refine ⟨⟨0,1,?_⟩,⟨1,2,?_⟩,fun _ => ⟨0,1,?_⟩⟩ <;>
    norm_num [E,O,T,labels] <;> omega

variable {a : Counts} {f : Groups q}

def linear (q : ℕ) (f : Groups q) (v : Columns → Vector) :=
  ∀ i, v (pool f) i=∑ z, v (f z) i

theorem linear_E (f : Groups q) : linear q f E := by
  intro i;rw [E,pool,pool,← sum_sub_distrib];rfl

theorem linear_O (f : Groups q) : linear q f O := by
  intro i;rw [O,pool,pool,← sum_sub_distrib];rfl

theorem linear_T (f : Groups q) : linear q f T := by
  intro i
  simp only [T,pool,sum_sub_distrib,sum_add_distrib]

variable [NeZero q]

theorem slopes {v : Columns → Vector} (l : linear q f v)
    (agree : ∀ z, slope (v (f z)) (v (f 0))) (i j) :
    v (pool f) i-v (pool f) j=(q:ℤ)*(v (f 0) i-v (f 0) j) := by
  rw [l i,l j,← sum_sub_distrib,sum_congr rfl (fun z _ => agree z i j),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem persist {v : Columns → Vector} (l : linear q f v)
    (agree : ∀ z, slope (v (f z)) (v (f 0))) (odd : Odd q)
    (m : oddGap (v (f 0))) : oddGap (v (pool f)) := by
  obtain ⟨i,j,g⟩ := m
  refine ⟨i,j,?_⟩
  have q2 : (q:ℤ)%2=1 := by have := Nat.odd_iff.mp odd;omega
  rw [slopes l agree,Int.mul_emod,q2,g];decide

theorem persist_T (agree : ∀ z, slope (T (f z)) (T (f 0)))
    (m : changes (T (f 0))) : changes (T (pool f)) := by
  obtain ⟨i,j,g⟩ := m
  refine ⟨i,j,sub_ne_zero.mp ?_⟩
  rw [slopes (linear_T f) agree]
  exact mul_ne_zero (Int.natCast_ne_zero.mpr (NeZero.ne q)) (sub_ne_zero.mpr g)

def newColumn (f : Groups q) (z : Fin q) (w : Fin 3) (c : Fin 4) :=
  z≠0 ∧ f z w c≠0

def hasEven (f : Groups q) := ∃ z w c, newColumn f z w c ∧ evenColour c
def hasOdd (f : Groups q) := ∃ z w c, newColumn f z w c ∧ ¬evenColour c

theorem both_parities (big : 1<q) (live : Live a (f 0))
    (e : ∀ z, slope (E (f z)) (E (f 0))) (o : ∀ z, slope (O (f z)) (O (f 0))) :
    hasEven f ∧ hasOdd f := by
  let z : Fin q := ⟨1,big⟩
  have nz : z≠0 := by intro t;exact absurd (congrArg Fin.val t) (by decide : (1:ℕ)≠0)
  constructor
  · by_contra no
    have vanish (i) : E (f z) i=0 := by
      have u : f z i 0=0 := by by_contra h;exact no ⟨z,i,0,⟨nz,h⟩,by norm_num [evenColour]⟩
      have v : f z i 2=0 := by by_contra h;exact no ⟨z,i,2,⟨nz,h⟩,by norm_num [evenColour]⟩
      rw [E,u,v,sub_zero]
    obtain ⟨i,j,h⟩ := live.e
    rw [← e z i j,vanish,vanish] at h
    contradiction
  · by_contra no
    have vanish (i) : O (f z) i=0 := by
      have u : f z i 1=0 := by by_contra h;exact no ⟨z,i,1,⟨nz,h⟩,by norm_num [evenColour]⟩
      have v : f z i 3=0 := by by_contra h;exact no ⟨z,i,3,⟨nz,h⟩,by norm_num [evenColour]⟩
      rw [O,u,v,sub_zero]
    obtain ⟨i,j,h⟩ := live.o
    rw [← o z i j,vanish,vanish] at h
    contradiction

end OrderFour.Ternary
