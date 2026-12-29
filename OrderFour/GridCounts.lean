import OrderFour.AnchorSupport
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


variable {I J' : Type}

def rawCount (B : Finset (ZMod N)) (x : ZMod n) : ℤ :=
  ((B.filter fun y => (y.val:ZMod n)=x).card:ℤ)

omit [NeZero N] [NeZero n] in
theorem parity_cell (B : Finset (ZMod N)) (d : ZMod N) (x : ZMod n) (eq : N=4*M) :
    (rawCount B x:ZMod 2)=(signed B eq false d x:ZMod 2)+(signed B eq true d x:ZMod 2) := by
  have h : ∀ k : ZMod 4, (1:ZMod 2) = (component false k:ZMod 2)+(component true k:ZMod 2) :=
    by decide
  have m : rawCount B x=∑ y ∈ B with (y.val:ZMod n)=x, (1:ℤ) := by simp [rawCount]
  rw [m,signed,signed,Int.cast_sum,Int.cast_sum,Int.cast_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [Int.cast_one]
  exact h _

variable (g : Face p q n I J') (hp : p.Prime) (hq : q.Prime) (odd : Odd M)
    (zero : mask B d=0) (ord : period d=n)

include g hp hq odd zero ord

theorem Face.parity (eq : N=4*M) (i j : I) (k l : J') :
    (rawCount B (g.cell i k)-rawCount B (g.cell i l))%2 =
    (rawCount B (g.cell j k)-rawCount B (g.cell j l))%2 := by
  have a := two_columns (g.law hp hq eq odd zero ord false) k l i j
  have b := two_columns (g.law hp hq eq odd zero ord true) k l i j
  have e : ((rawCount B (g.cell i k)-rawCount B (g.cell i l) : ℤ):ZMod 2) =
      ((rawCount B (g.cell j k)-rawCount B (g.cell j l) : ℤ):ZMod 2) := by
    rw [Int.cast_sub,Int.cast_sub,parity_cell B d _ eq,parity_cell B d _ eq,parity_cell B d _ eq,
      parity_cell B d _ eq,add_sub_add_comm,add_sub_add_comm (signed B eq false d (g.cell j k) : ZMod 2),
      ← Int.cast_sub,← Int.cast_sub,← Int.cast_sub,← Int.cast_sub,a,b]
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp e

theorem Face.values (eq : N=4*M) {f : I → J' → Fin 4 → ℤ}
    (m : ∀ i j, population eq B (g.cell i j)=f i j) (b : Bool) :
    Tables.Additive (fun i j => combine (colour eq d) b (f i j)) := by
  have h := g.law hp hq eq odd zero ord b
  simp only [tally_signed,m] at h
  exact h

theorem Face.real_odd {f : I → J' → Fin 4 → ℤ} (m : ∀ i j, population eq B (g.cell i j)=f i j)
    (c : colour eq d=1 ∨ colour eq d=3) :
    Tables.Additive (fun i j => f i j 0-f i j 2) := by
  have h := g.values hp hq odd zero ord eq m false
  rcases c with h1|h1
  · simp only [h1,fun i j => (component_vectors (f i j)).1] at h
    exact h
  · simp only [h1,fun i j => (component_vectors (f i j)).2.2.2.1] at h
    exact h

theorem Face.imag_odd {f : I → J' → Fin 4 → ℤ} (m : ∀ i j, population eq B (g.cell i j)=f i j)
    (c : colour eq d=1 ∨ colour eq d=3) :
    Tables.Additive (fun i j => f i j 1-f i j 3) := by
  have h := g.values hp hq odd zero ord eq m true
  rcases c with h1|h1
  · simp only [h1,fun i j => (component_vectors (f i j)).2.1] at h
    exact h
  · intro a b i j
    have v := h a b i j
    simp only [h1,fun i j => (component_vectors (f i j)).2.2.2.2.1] at v
    dsimp only
    omega

theorem Face.two {f : I → J' → Fin 4 → ℤ} (m : ∀ i j, population eq B (g.cell i j)=f i j)
    (c : colour eq d=2) :
    Tables.Additive (fun i j => f i j 0+f i j 2-f i j 1-f i j 3) := by
  have h := g.values hp hq odd zero ord eq m false
  simp only [c,fun i j => (component_vectors (f i j)).2.2.1] at h
  exact h

end OrderFour.Ternary
