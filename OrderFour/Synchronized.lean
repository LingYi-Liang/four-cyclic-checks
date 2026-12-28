import OrderFour.Marking
import OrderFour.Shears

/- Synchronisation of edge labels. The input is phrased at the level
of individual histories and local stopping alternatives. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour
open Histories OrderFour.Uniform OrderFour.Pure Tiling Finset
open scoped Classical

def chosen {p : ℕ} (d : ℕ) (a : Trace p) : Finset (Fin d) :=
  univ.filter fun i => ∃ w : Trace p, w.length = i.val ∧
    ∃ j, ((j,true)::w) <:+ a

/-- The two complete histories of a fixed object can differ in
the order of the axes. Their physical digits are compared separately. -/
theorem same_history {p q u v k : ℕ}
    {M : Word p → Word q → ℕ} {H : Trace p → Trace q → Prop}
    (r : Readings p q u v k M H) {a x b y} (ha : H a b) (hx : H x y)
    (ea : digits a = digits x) (eb : digits b = digits y) : a=x ∧ b=y := by
  have ax : Before x a := by unfold Before; rw [ea]
  have by' : Before b y := by unfold Before; rw [eb]
  obtain ⟨tx,ty,_⟩ := r.intersection ha hx ax by'
  have la : a.length=x.length := by simpa using congrArg List.length ea
  have lb : b.length=y.length := by simpa using congrArg List.length eb
  exact ⟨(tx.eq_of_length la.symm).symm,ty.eq_of_length lb⟩

def binary (t : Bool) : Finset (Fin 2) := {if t then 1 else 0}

/-- Two complete readings of the same object after the common
binary test. The other targets can vary independently. -/
def Compared (p q u v : ℕ) {a b : ℕ}
    (L L' : Finset (Fin a)) (R R' : Finset (Fin b)) : Prop :=
  ∃ M H, Readings p q u v 1 M H ∧
    ∃ w w' z z', H w z ∧ H w' z' ∧
      digits w = digits w' ∧ digits z = digits z' ∧
      L = chosen a w ∧ L' = chosen a w' ∧ R = chosen b z ∧ R' = chosen b z'

theorem Compared.same {p q u v a b : ℕ} {L L' : Finset (Fin a)} {R R' : Finset (Fin b)}
    (f : Compared p q u v L L' R R') : L=L' ∧ R=R' := by
  obtain ⟨_,_,r,w,w',z,z',ha,hb,hx,hy,rfl,rfl,rfl,rfl⟩ := f
  obtain ⟨rfl,rfl⟩ := same_history r ha hb hx hy
  exact ⟨rfl,rfl⟩

variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}

/-- The stopping populations, their two local alternatives, and
the remaining complete readings when a common binary test is available. -/
structure Marked (h : Primes p q) (A B : Finset (Cyclic p q a b)) where
  u : ℕ
  v : ℕ
  polar : ↥A → ↥B → Bool
  l : ↥A → ↥B → Finset (Fin a)
  r : ↥A → ↥B → Finset (Fin b)
  cuts : Cuts ↥A ↥B
  back : Cuts ↥B ↥A
  forward : Atoms.Model p q u v cuts
  reverse : Atoms.Model p q u v back
  localRow : forward.present polar (fun x => decide (lowBit x.val = 1))
  localCol : reverse.present (fun y x => !(polar x y)) (fun y => decide (lowBit y.val = 1))
  leftCount : ∀ x y, (l x y).card = u
  rightCount : ∀ x y, (r x y).card = v
  size : B.card = 2*p^u*q^v
  row : ∀ y x z, x ≠ z → separates (h.coords a b)
    (binary (polar x y)) (l x y) (r x y) x.val z.val
  col : ∀ x y w, y ≠ w → separates (h.coords a b)
    (flip (binary (polar x y))) (flip (l x y)) (flip (r x y)) y.val w.val
  readRow : ∀ t, (∀ x y, polar x y = t) → ∀ x y w,
    Compared p q u v (l x y) (l x w) (r x y) (r x w)
  readCol : ∀ t, (∀ x y, polar x y = t) → ∀ x z y,
    Compared p q u v (flip (l x y)) (flip (l z y)) (flip (r x y)) (flip (r z y))

omit [NeZero p] [NeZero q] in
theorem Marked.synchronize [Nonempty ↥A] [Nonempty ↥B] (e : Marked h A B) :
    ∃ t L R, ∀ x y, e.polar x y = t ∧ e.l x y = L ∧ e.r x y = R := by
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥A)
  obtain ⟨y⟩ := (inferInstance : Nonempty ↥B)
  have bin : ∃ t, ∀ i j, e.polar i j = t := by
    rcases Atoms.oneType e.forward e.reverse e.localRow e.localCol with l|r
    · exact ⟨false,l⟩
    · exact ⟨true,r⟩
  obtain ⟨t,g⟩ := bin
  refine ⟨t,e.l x y,e.r x y,fun i j => ⟨g i j,?_⟩⟩
  obtain ⟨hx,hy⟩ := (e.readRow t g i j y).same
  obtain ⟨hu,hv⟩ := (e.readCol t g i x y).same
  have h1 := congrArg OrderFour.Pure.flip hu
  have h2 := congrArg OrderFour.Pure.flip hv
  rw [OrderFour.Pure.flip_flip,OrderFour.Pure.flip_flip] at h1 h2
  exact ⟨hx.trans h1,hy.trans h2⟩

theorem Marked.hits (e : Marked h A B) (ha : A.Nonempty) (hb : B.Nonempty) :
    Hits h A B := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  let i : ↥A := ⟨x,hx⟩
  let j : ↥B := ⟨y,hy⟩
  have : Nonempty ↥A := ⟨i⟩
  have : Nonempty ↥B := ⟨j⟩
  obtain ⟨t,L,R,sync⟩ := e.synchronize
  refine hit_from_uniform h (binary t) L R ?_ ?_ ?_
  · obtain ⟨_,hl,hr⟩ := sync i j
    rw [← hl,← hr,count,e.leftCount,e.rightCount,binary,card_singleton,pow_one,e.size]
  · intro s hs z hz ne
    let v : ↥A := ⟨s,hs⟩
    let w : ↥A := ⟨z,hz⟩
    have hh := e.row j v w (fun f => ne (congrArg Subtype.val f))
    obtain ⟨ht,hl,hr⟩ := sync v j
    rwa [ht,hl,hr] at hh
  · intro s hs z hz ne
    let v : ↥B := ⟨s,hs⟩
    let w : ↥B := ⟨z,hz⟩
    have hh := e.col i v w (fun f => ne (congrArg Subtype.val f))
    obtain ⟨ht,hl,hr⟩ := sync i v
    rwa [ht,hl,hr] at hh

/-- Reduction to constructing compatible marked paths. It is enough
to give a construction in one orientation, applied also to the transpose. -/
theorem of_markings (h : Primes p q)
    (existence : ∀ X Y : Finset (Cyclic p q a b), Spectral X Y → Y.card % 4 = 2 →
      Nonempty (Marked h X Y)) : FirstDifference h a b := by
  intro A B sp hm
  obtain ⟨m⟩ := existence A B sp hm
  exact m.hits sp.1 sp.symm.1

end OrderFour
