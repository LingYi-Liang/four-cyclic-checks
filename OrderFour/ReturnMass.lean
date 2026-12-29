import OrderFour.HigherParity
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}

variable [NeZero q] {u v c d : ℕ}
variable (g : Layout q a b u v c d eq A B D)
variable (t : Stem q b v) (s : Stem 3 a u) (i j : Fin q)

def excess (eq : N=4*M) (D : Finset (ZMod N)) (q a b h k : ℕ) :=
  byColour eq D q a b h k 0-byColour eq D q a b h k 2

def drift (eq : N=4*M) (D : Finset (ZMod N)) (t : Stem q b v) (i j : Fin q)
    (s : Stem 3 a u) :=
  excess eq D q s.r (t.r+1) s.h (child q t.r t.h i) -
  excess eq D q s.r (t.r+1) s.h (child q t.r t.h j)

def markedAt (D : Finset (ZMod N)) (q v : ℕ) (s : Stem 3 a u) :=
  ∃ x ∈ D, atNode 3 s.r s.h x ∧ ¬atNode q (v+1) 0 x

omit [NeZero N] [NeZero q] in
theorem drift_split (lt : s.r<a) :
    drift eq D t i j s=∑ k, drift eq D t i j (s.extend k) := by
  simp only [drift,excess,fun k => (s.more k lt).1,fun k => (s.more k lt).2,
    sum_sub_distrib,byColour_left]

omit [NeZero N] [NeZero q] in
theorem drift_row (nz : drift eq D t i j s≠0) :
    ∃ x ∈ D, atNode 3 s.r s.h x ∧ atNode q (v+1) 0 x := by
  by_contra no
  have vanish (l : Fin q) (m : Fin 4) :
      byColour eq D q s.r (t.r+1) s.h (child q t.r t.h l) m=0 := by
    by_contra ne
    obtain ⟨x,hx,⟨a,b⟩,_⟩ := in_box ne
    exact no ⟨x,hx,a,t.under l b⟩
  simp only [drift,excess,vanish,sub_zero,ne_eq,not_true_eq_false] at nz

omit [NeZero q] [NeZero N] in
theorem marked_descend (lt : s.r<a) (m : markedAt D q v s) :
    ∃ i, markedAt D q v (s.extend i) := by
  obtain ⟨x,hx,l,r⟩ := m
  let i := letter 3 s.r x
  refine ⟨i,x,hx,?_,r⟩
  rw [(s.more i lt).1,(s.more i lt).2]
  exact (at_child _).mpr ⟨l,rfl⟩

include g in
theorem Layout.region (l : Fin 3) (w : Fin q) :
    byColour eq A q (s.r+1) (t.r+1) (child 3 s.r s.h l) (child q t.r t.h w)=
      byColour eq D q (s.r+1) (t.r+1) (child 3 s.r s.h l) (child q t.r t.h w) := by
  funext k
  unfold byColour
  congr 2
  ext x
  rw [mem_filter,mem_filter]
  exact ⟨fun ⟨hx,a⟩ => ⟨(g.whole x).mpr ⟨hx,((s.under l a.1.1).before (Nat.le_succ _)),
      (t.under w a.1.2).before (Nat.le_succ _)⟩,a⟩,fun ⟨hx,a⟩ => ⟨g.inside hx,a⟩⟩

include g in
theorem Layout.child_mass (gt : t.r<b) (active : g.both t)
    (m : s.r<a) {l : Fin 3} (nz : l≠0) (hit : g.release3 s l≠0) :
    ChildMass q eq A B (fun k => drift eq D t i j (s.extend k)) := by
  obtain ⟨x,hx,z,hz,ne,col,size⟩ := g.higher t s gt active m nz hit
  obtain ⟨face,law⟩ := crt_face (N:=N) g.primes.pq size
    (siblings.kids s.h (id : Fin 3 → Fin 3)) (siblings.kids t.h (fun o : Bool => if o then j else i))
  refine ⟨x,hx,z,hz,ne,col,face,fun k => ?_⟩
  have entry (b : Bool) : population eq A (face.cell k b)=
      byColour eq D q (s.r+1) (t.r+1) (child 3 s.r s.h k)
        (child q t.r t.h (if b then j else i)) :=
    (box_population (law k b)).trans (g.region t s k _)
  simp only [drift,excess,(s.more k m).1,(s.more k m).2,entry]
  rfl

end OrderFour.Ternary
