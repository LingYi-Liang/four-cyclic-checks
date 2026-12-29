import OrderFour.BlockAtCut
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Tiling.Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

open Histories Atoms Tiling
variable {D W : Finset (Cyclic p q a b)}
variable {c t : Cyclic p q a b → Bool}
variable {H H' : Cyclic p q a b → Cyclic p q a b → Finset (Fin a)}
variable {G G' : Cyclic p q a b → Cyclic p q a b → Finset (Fin b)}
variable {τ : Perms p} {σ : Perms q}


variable {x z : ↥A} {y w : ↥B}

/-- The first binary change in each column, listed with physical
depths and the unfiltered paths reaching it. -/
structure Stops (h : Primes p q) (e : Bool) (u v : ℕ) (f : ↥A → ↥B → Bool)
    (l : ↥A → ↥B → Finset (Fin a)) (r : ↥A → ↥B → Finset (Fin b)) where
  sweep : Sweep h e u v l r
  nl : ↥A → ↥B → ℕ
  nr : ↥A → ↥B → ℕ
  cut : ↥A → ↥B → Cut h e l r
  inside : ∀ (x : ↥A) (y : ↥B), x.val ∈ (cut x y).rows ∧ y.val ∈ (cut x y).cols
  direction : ∀ x y, f x y = decide (ByLow (cut x y).cols (cut x y).cg)
  parent : ∀ (x : ↥A) (y : ↥B) (z : ↥A), z.val ∈ (cut x y).rows ↔
    prefixOf (lettersP h x.val) (nl x y)=prefixOf (lettersP h z.val) (nl x y) ∧
    prefixOf (lettersQ h x.val) (nr x y)=prefixOf (lettersQ h z.val) (nr x y)
  same : ∀ (x : ↥A) (y : ↥B) (z : ↥A), z.val ∈ (cut x y).rows → nl z y=nl x y ∧ nr z y=nr x y ∧ cut z y=cut x y
  dual : ∀ (x : ↥A) (y : ↥B) w, w ∈ (cut x y).cols →
    prefixOf (lettersP h y.val) (a-nl x y)=prefixOf (lettersP h w) (a-nl x y) ∧
    prefixOf (lettersQ h y.val) (b-nr x y)=prefixOf (lettersQ h w) (b-nr x y)
  route : ∀ i j, let c := PlanL h A (fun x => l x j)
                 let d := PlanR h A (fun x => r x j)
                 Walk c d (trace c i (nl i j)) (trace d i (nr i j))

variable (s : Stops h e u v f l r)

def Stops.tag (x : ↥A) (y : ↥B) := if f x y then (s.cut x y).rg x.val else bit x.val

theorem Stops.together (hz : z.val ∈ (s.cut x y).rows) :
    (s.nl z y=s.nl x y ∧ s.nr z y=s.nr x y) ∧ f z y=f x y := by
  have same := s.same x y z hz
  refine ⟨⟨same.1,same.2.1⟩,?_⟩
  rw [s.direction,s.direction,same.2.2]

theorem Stops.split (sp : Spectral A B) (two : B.card%4=2)
    (ne : x ≠ z) (ok : y.val ∈ Live h A B l r τ σ x.val)
    (ok' : y.val ∈ Live h A B l r τ σ z.val) : s.tag x y ≠ s.tag z y := by
  obtain ⟨hx,hy⟩ := s.inside x y
  obtain ⟨hz,diff⟩ := (s.cut x y).rows_together s.sweep sp two hx hy ne ok ok'
  have same := s.same x y z hz
  have eq := s.together (x:=x) (y:=y) (z:=z) hz
  rw [tag,tag,eq.2,same.2.2]
  cases t : f x y
  · have odd := Nat.coprime_two_left.mp ((h.cp.pow_right a).mul_right (h.cq.pow_right b))
    have g := (s.cut x y).gate.directions sp (Nat.mul_assoc _ _ _) odd
    rw [s.direction] at t
    have low := g.resolve_right (of_decide_eq_false t)
    exact low _ hx _ hz diff
  · exact diff

def Stops.single (sp : Spectral A B) (two : B.card%4=2) :
    Single h e u v A B f l r where
  nl := s.nl
  nr := s.nr
  group := s.tag
  lc := fun x y => (s.sweep.counts sp two x y).1
  rc := fun x y => (s.sweep.counts sp two x y).2
  route := s.route
  first := by
    intro x y z _ _ p
    obtain ⟨hl,hr⟩ := current_fits p
    simp only [Fits,trace_digits,prefix_length] at hl hr
    have mem := (s.parent x y z).mpr ⟨hl,hr⟩
    have a := s.together (x:=x) (y:=y) (z:=z) mem
    exact ⟨a.1.1,a.1.2,a.2⟩
  low := by intro x y lo; simp [tag,lo]
  run := fun t d => ⟨_,s.sweep.total sp two,s.sweep.apply sp two t d⟩
  both := by
    intro τ σ x z y ne ok ok'
    refine ⟨s.split sp two ne ok ok',?_⟩
    intro hi w hw nw
    obtain ⟨hx,hy⟩ := s.inside x y
    obtain ⟨mem,dif⟩ := (s.cut x y).cols_together s.sweep sp two hx hy nw ok hw
    rw [s.direction] at hi
    have diff := of_decide_eq_true hi _ hy _ mem dif
    exact fun h => diff (by unfold bit; rw [h])

end OrderFour.History
