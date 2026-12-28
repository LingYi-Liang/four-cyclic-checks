import OrderFour.Stops
import OrderFour.Uniform
import Mathlib.Data.Finset.Max

/- Identify the actual atoms of the common refinement by the two
longest words. Connect the crossing argument to the parity argument. -/
set_option autoImplicit false
namespace OrderFour.Atoms
open Histories Uniform Finset

variable {p q u v : ℕ}
variable {X Y : Type*} [Fintype X]

def bucket (α : X → Word p) (β : X → Word q) (i : Word p) (j : Word q) : Finset X :=
  univ.filter (fun x => i <:+ α x ∧ j <:+ β x)

/-- Stops of each column on the same word populations. There is
no assumption about how stops in different columns intersect. -/
structure Model (p q u v : ℕ) (P : Cuts X Y) where
  α : X → Word p
  β : X → Word q
  a : X → Y → Trace p
  b : X → Y → Trace q
  H : Trace p → Trace q → Prop
  data : Readings p q u v 2 (fun i j => (bucket α β i j).card) H
  reached : ∀ x y, H (a x y) (b x y)
  own : ∀ x y, x ∈ P y x
  flat : ∀ x y z, z ∈ P y x → P y z = P y x
  whole : ∀ x y, P y x = bucket α β (digits (a x y)) (digits (b x y))

variable {P : Cuts X Y} (r : Model p q u v P)

theorem memBucket {α : X → Word p} {β : X → Word q} {i : Word p} {j : Word q} {x : X} :
    x ∈ bucket α β i j ↔ i <:+ α x ∧ j <:+ β x := by
  simp [bucket]

theorem Model.words (x : X) (y : Y) (z : X) :
    z ∈ P y x ↔ digits (r.a x y) <:+ r.α z ∧ digits (r.b x y) <:+ r.β z := by
  rw [r.whole,memBucket]

theorem Model.ownWords (x : X) (y : Y) :
    digits (r.a x y) <:+ r.α x ∧ digits (r.b x y) <:+ r.β x :=
  (r.words x y x).mp (r.own x y)

variable [DecidableEq X] [Fintype Y]

include r in
theorem Model.memPart (x z : X) :
    z ∈ part P x ↔ ∀ y, z ∈ P y x := by
  constructor
  · intro h y
    have he : P y z = P y x := congrFun (mem_filter.mp h).2 y
    rw [← he]
    exact r.own z y
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,funext fun y => r.flat x y z (h y)⟩

theorem Model.atom [Nonempty Y] (x : X) :
    ∃ y t, (part P x).card = 2 * p^(u-weight (r.a x y)) * q^(v-weight (r.b x t)) := by
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun j => (digits (r.a x j)).length)
    univ_nonempty
  obtain ⟨t,_,ht⟩ := exists_max_image univ (fun j => (digits (r.b x j)).length)
    univ_nonempty
  have ax (j : Y) : Before (r.a x j) (r.a x y) :=
    suffix_order (r.ownWords x j).1 (r.ownWords x y).1 (hy j (mem_univ j))
  have bx (j : Y) : Before (r.b x j) (r.b x t) :=
    suffix_order (r.ownWords x j).2 (r.ownWords x t).2 (ht j (mem_univ j))
  have e : part P x = bucket r.α r.β (digits (r.a x y)) (digits (r.b x t)) := by
    ext z
    rw [r.memPart,memBucket]
    constructor
    · intro h
      exact ⟨((r.words _ _ _).mp (h y)).1,((r.words _ _ _).mp (h t)).2⟩
    · rintro ⟨ha,hb⟩ j
      exact (r.words _ _ _).mpr ⟨(ax j).trans ha,(bx j).trans hb⟩
  refine ⟨y,t,?_⟩
  rw [e]
  exact (r.data.intersection (r.reached x y) (r.reached x t) (ax t) (bx y)).2.2

def Model.blocked (x : X) (y : Y) : Prop :=
  Stuck (fun w => (bucket r.α r.β w (digits (r.b x y))).card) (r.a x y) ∧
  Stuck (fun w => (bucket r.α r.β (digits (r.a x y)) w).card) (r.b x y)

theorem Model.wholeAtom (x : X) (y : Y) (h : r.blocked x y) : P y x = part P x := by
  ext z
  rw [r.memPart]
  refine ⟨fun hz t => ?_,fun he => he y⟩
  have pre := r.data.terminal (r.reached x y) (r.reached x t) h.1 h.2
    (r.ownWords x y).1 (r.ownWords x t).1 (r.ownWords x y).2 (r.ownWords x t).2
  obtain ⟨ha,hb⟩ := (r.words _ _ _).mp hz
  exact (r.words _ _ _).mpr
    ⟨(before_tag pre.1).trans ha,(before_tag pre.2).trans hb⟩

/-- The low and high alternatives are local to a single column.
The size of an atom and non-refinement are conclusions. -/
def Model.present (f : X → Y → Bool) (bit : X → Bool) : Prop :=
  (∀ x y, f x y = false → (zeros bit (P y x)).card % 2 = 1) ∧
  (∀ x y, f x y = true →
    (∀ z ∈ P y x, bit z = bit x) ∨ (r.blocked x y ∧ Paired bit (P y x)))

theorem Model.stops [Nonempty Y] {f : X → Y → Bool} {bit : X → Bool}
    (h : r.present f bit) : Stops f bit P := by
  refine ⟨r.own,r.flat,?_,h.1,?_⟩
  · intro x
    obtain ⟨y,t,ht⟩ := r.atom x
    rw [ht]
    exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  · intro x y hxy
    exact (h.2 x y hxy).imp_right fun hb => ⟨r.wholeAtom x y hb.1,hb.2⟩

theorem oneType [Nonempty Y] [DecidableEq Y] [Nonempty X] {f : X → Y → Bool}
    {bit : X → Bool} {gb : Y → Bool} {Q : Cuts Y X} (s : Model p q u v Q)
    (h : r.present f bit) (hh : s.present (fun y x => !(f x y)) gb) :
    (∀ x y, f x y = false) ∨ (∀ x y, f x y = true) :=
  homogeneous (r.stops h) (s.stops hh)

end OrderFour.Atoms
