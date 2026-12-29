import OrderFour.Passage
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Selections Histories Atoms Finset
open scoped Classical
variable {p q m n : ℕ} {X Y : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {S : Finset X}
variable {choose : X → Y} {left right : Y → ℕ}

def Reading (P : Plan X p) (S : Finset X) (m : ℕ) :=
  Active P S m ∨ ((∀ x ∈ S, m ∉ P.marks x) ∧ Constant P S m)

/-- At an internal node read one physical digit on all its rows.
At a leaf every row visits the same first binary change. -/
inductive OpeningTree (P : Plan X p) (Q : Plan X q) (choose : X → Y)
    (left right : Y → ℕ) : Finset X → ℕ → ℕ → Prop
  | stop {S : Finset X} {m n : ℕ}
      (ends : ∀ x ∈ S, left (choose x)=m ∧ right (choose x)=n ∧
        ∀ z ∈ S, choose z=choose x) : OpeningTree P Q choose left right S m n
  | lp {S : Finset X} {m n : ℕ}
      (read : Reading P S m)
      (kids : ∀ i, OpeningTree P Q choose left right (child P S m i) (m+1) n) :
      OpeningTree P Q choose left right S m n
  | lq {S : Finset X} {m n : ℕ}
      (read : Reading Q S n)
      (kids : ∀ i, OpeningTree P Q choose left right (child Q S n i) m (n+1)) :
      OpeningTree P Q choose left right S m n

omit [Fintype X] in
theorem Reading.flag (read : Reading P S m) {x : X} (hx : x ∈ S)
    (off : m ∉ P.marks x) : ∀ z ∈ S, P.seq z m=P.seq x m := by
  rcases read with t|⟨_,i,eq⟩
  · exact (off (t x hx)).elim
  exact fun z hz => (eq _ hz).trans (eq _ hx).symm

omit [Fintype X] in
theorem Reading.on (read : Reading P S m) {x : X} (hx : x ∈ S)
    (pass : m ∈ P.marks x) : Active P S m :=
  read.resolve_right fun t => t.1 x hx pass

theorem OpeningTree.follow (tree : OpeningTree P Q choose left right S m n)
    (x : X) (hx : x ∈ S)
    (atNode : current P Q (trace P x m) (trace Q x n)=S)
    (seen : Walk P Q (trace P x m) (trace Q x n)) :
    let a := trace P x (left (choose x))
    let b := trace Q x (right (choose x))
    Walk P Q a b ∧ ∀ z ∈ current P Q a b, choose z=choose x := by
  induction tree with
  | stop ends =>
    obtain ⟨e,f,k⟩ := ends _ hx
    dsimp only
    rw [e,f,atNode]
    exact ⟨seen,k⟩
  | @lp s m n read _ ih =>
    have w : Walk P Q (trace P x (m+1)) (trace Q x n) := by
      rw [trace]
      by_cases sel : m ∈ P.marks x
      · rw [decide_eq_true sel]
        exact .bp seen (by rw [atNode,trace_length]; exact read.on hx sel)
      · rw [decide_eq_false sel]
        apply Walk.lp seen
        change ∀ z ∈ current P Q _ _, P.seq z (trace P x m).length=P.seq x m
        rw [atNode,trace_length]
        exact read.flag hx sel
    have eq : current P Q (trace P x (m+1)) (trace Q x n)=child P s m (P.seq x m) := by
      rw [trace,current_next,atNode,trace_length]
    exact ih (P.seq x m) (mem_filter.mpr ⟨hx,rfl⟩) eq w
  | @lq s m n read _ ih =>
    have sw : current Q P (trace Q x n) (trace P x m)=s := by
      rw [current,bucket_swap]
      exact atNode
    have w : Walk P Q (trace P x m) (trace Q x (n+1)) := by
      rw [trace]
      by_cases sel : n ∈ Q.marks x
      · rw [decide_eq_true sel]
        exact .bq seen (by rw [sw,trace_length]; exact read.on hx sel)
      · rw [decide_eq_false sel]
        apply Walk.lq seen
        change ∀ z ∈ current Q P _ _, Q.seq z (trace Q x n).length=Q.seq x n
        rw [sw,trace_length]
        exact read.flag hx sel
    have eq : current P Q (trace P x m) (trace Q x (n+1))=child Q s n (Q.seq x n) := by
      rw [current,bucket_swap]
      change current Q P (trace Q x (n+1)) (trace P x m)=_
      rw [trace,current_next,sw,trace_length]
    exact ih (Q.seq x n) (mem_filter.mpr ⟨hx,rfl⟩) eq w

theorem OpeningTree.from_root (tree : OpeningTree P Q choose left right univ 0 0) (x : X) :
    let a := trace P x (left (choose x))
    let b := trace Q x (right (choose x))
    Walk P Q a b ∧ ∀ z ∈ current P Q a b, choose z=choose x :=
  tree.follow x (mem_univ _) (root_bucket _ _) .root

end OrderFour.History
