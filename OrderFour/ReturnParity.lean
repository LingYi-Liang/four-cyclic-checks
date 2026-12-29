import OrderFour.ReturnMass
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

def Layout.gap (s : Stem 3 a u) : ℤ := gapAt B q (a-s.r) d 0 g.second

include g

theorem Layout.branch (m : s.r<a) (k l : Fin 3) (diff : k≠l)
    (left : markedAt D q v (s.extend k)) (right : drift eq D t i j (s.extend l)≠0) :
    BranchCounts q A B (g.release3 s) := by
  obtain ⟨x,hx,mx,nx⟩ := left
  obtain ⟨z,hz,mz,nz⟩ := drift_row _ _ _ _ right
  rw [(s.more k m).1,(s.more k m).2] at mx
  rw [(s.more l m).1,(s.more l m).2] at mz
  have d3 := child_differ mx mz diff
  have dq : Differ q v x z :=
    ⟨(g.row hx).2.same (g.row hz).2,fun e => nx (Nat.ModEq.trans
      (same_letter.mpr ⟨(g.row hx).2.same (g.row hz).2,e⟩) nz)⟩
  have := g.splitQ
  have size := diff_order g.primes.left g.primes.right g.primes.pq g.size m (by omega) d3 dq
  rw [show a-s.r=a-(s.r+1)+1 by omega,show b-v=d+1 by omega] at size
  obtain ⟨face,law⟩ := crt_face (N:=N) g.primes.pq size (siblings.kids 0 (id : Fin 3 → Fin 3))
    (siblings.kids 0 (fun o : Bool => if o then g.second else 0))
  refine ⟨x,g.inside hx,z,g.inside hz,d3.ne,face,fun w => ?_⟩
  rw [box_raw (law w false),box_raw (law w true)]
  unfold Layout.release3 gapAt
  simp only [id_eq,Bool.false_eq_true,↓reduceIte,child_zero]

theorem Layout.last_return (m : s.r=a)
    (left : markedAt D q v s) (right : drift eq D t i j s≠0) :
    LastReturn q A B (g.gap s) := by
  obtain ⟨x,hx,mx,nx⟩ := left
  obtain ⟨z,hz,mz,nz⟩ := drift_row _ _ _ _ right
  rw [m] at mx mz
  have dq : Differ q v x z :=
    ⟨(g.row hx).2.same (g.row hz).2,fun e => nx (Nat.ModEq.trans
      (same_letter.mpr ⟨(g.row hx).2.same (g.row hz).2,e⟩) nz)⟩
  have := g.splitQ
  have size := last_order g.primes.right g.primes.pq.symm
    (show N=4*(q^b*3^a) by rw [g.size,mul_comm (q^b)]) (by omega) dq (mx.same mz)
  rw [show b-v=d+1 by omega] at size
  obtain ⟨key,step,law⟩ := simple_line (N:=N) size
    (siblings.kids 0 (fun o : Bool => if o then g.second else 0))
  have counts (i : Bool) : rawCount B (key i) =
      totalAt B q 0 (d+1) 0 (child q d 0 (if i then g.second else 0)) := by
    apply box_raw
    intro x
    rw [law]
    exact (and_iff_right (show atNode 3 0 0 x by simp [atNode,Nat.ModEq,Nat.mod_one])).symm
  refine ⟨x,g.inside hx,z,g.inside hz,dq.ne,d+1,size,key false,key true,step _ _,?_⟩
  rw [counts,counts,Layout.gap,m,Nat.sub_self,gapAt]
  simp only [Bool.false_eq_true,↓reduceIte,child_zero]

theorem Layout.total_gap (m : s.r<a) (k : Fin 3) :
    g.gap (s.extend k)=∑ j, g.release3 s j := by
  unfold Layout.gap Layout.release3 gapAt
  rw [(s.more k m).1,sum_sub_distrib,total_left,total_left]

theorem Layout.initial_gap (m : s.r<a) :
    g.release3 s 0=g.gap s := by
  unfold Layout.release3 Layout.gap
  rw [show a-(s.r+1)+1=a-s.r by omega,child_zero]

def Layout.backward (gt : t.r<b) (active : g.both t) :
    Backward q eq A B (Stem 3 a u) where
  remaining := fun s => a-s.r
  mass := drift eq D t i j
  marked := markedAt D q v
  gap := g.gap
  last := by
    intro s e
    exact g.last_return t s i j (by have := s.hi;omega)
  step := by
    intro s e
    have m : s.r<a := by omega
    refine ⟨s.extend,g.release3 s,?_,drift_split _ _ _ _ m,marked_descend _ m,?_,
      g.initial_gap s m,g.total_gap s m,g.branch t s i j m⟩
    · intro k
      rw [(s.more k m).1]
      omega
    by_cases all : ∀ k, k≠0 → g.release3 s k=0
    · exact Or.inl all
    push Not at all
    obtain ⟨k,nz,ne⟩ := all
    exact Or.inr (g.child_mass t s i j gt active m nz ne)

end OrderFour.Ternary
