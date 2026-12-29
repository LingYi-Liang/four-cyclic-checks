import OrderFour.PhysicalAnchor
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}

variable [NeZero q] {u v c d : ℕ}
variable (g : Layout q a b u v c d eq A B D)
variable {i j : Fin 3} {l : Fin 4} {t : Fin q}
include g

omit g [NeZero q] [NeZero N] in
theorem large_letter (p : (six eq D q u r h).h1>0 ∨ (six eq D q u r h).h2>0) :
    ∃ x ∈ D, (∃ i : Fin 3, i≠0 ∧ atNode 3 (u+1) (child 3 u 0 i) x) ∧
      atNode q r h x ∧ colour eq x=0 := by
  have pick (i : Fin 3) (nz : i≠0)
      (b : byColour eq D q (u+1) r (child 3 u 0 i) h 0>0) :
      ∃ x ∈ D, (∃ i : Fin 3, i≠0 ∧ atNode 3 (u+1) (child 3 u 0 i) x) ∧
        atNode q r h x ∧ colour eq x=0 := by
    obtain ⟨x,hx,⟨l,r⟩,c⟩ := in_box b.ne'
    exact ⟨x,hx,⟨i,nz,l⟩,r,by simpa using c⟩
  exact p.elim (pick 1 (by decide)) (pick 2 (by decide))

theorem Layout.rows_at {s t : Fin q} (lt : r<b) (ne : s≠t)
    (p : (six eq D q u (r+1) (child q r h s)).h1>0 ∨
         (six eq D q u (r+1) (child q r h s)).h2>0)
    (l : Fin 4) (pos : byColour eq D q (u+1) (r+1) (child 3 u 0 0) (child q r h t) l>0)
    (cond : ZMod 4 → Prop) (test : cond (0-(l.val:ZMod 4))) :
    RowsAt eq A B (g.groups (b-(r+1))) cond := by
  obtain ⟨x,hx,⟨i,nz,left⟩,right,col⟩ := large_letter p
  obtain ⟨z,hz,⟨a1,a2⟩,col'⟩ := in_box pos.ne'
  have d3 := child_differ left a1 nz
  have dq := child_differ right a2 ne
  have := g.split3
  have sz := diff_order g.primes.left g.primes.right g.primes.pq g.size (by omega) lt d3 dq
  rw [show a-u=c+1 by omega,show b-r=b-(r+1)+1 by omega] at sz
  obtain ⟨face,law⟩ := crt_face (N:=N) g.primes.pq sz (siblings.kids 0 g.tag)
    (siblings.kids 0 (id : Fin q → Fin q))
  exact ⟨x,g.inside hx,z,g.inside hz,d3.ne,by rw [map_sub,col,col'];exact test,
    face,fun i j => box_population (law i j)⟩

theorem Layout.finish_forward (h : ℕ) (pos : (six eq D q u b h).h1>0)
    (odd : (six eq D q u b h).l1>0) : LastForward eq A B (g.listed 0) := by
  obtain ⟨x,hx,⟨i,nz,left⟩,right,col⟩ := large_letter (Or.inl pos)
  have e : byColour eq D q (u+1) b (child 3 u 0 0) h 1>0 := odd
  obtain ⟨z,hz,⟨a1,a2⟩,col'⟩ := in_box e.ne'
  have d3 := child_differ left a1 nz
  have := g.split3
  have sz := last_order g.primes.left g.primes.pq g.size (by omega) d3 (right.same a2)
  rw [show a-u=c+1 by omega] at sz
  obtain ⟨key,steps,law⟩ := simple_line (N:=N) sz (siblings.kids 0 g.tag)
  refine ⟨x,g.inside hx,z,g.inside hz,d3.ne,by rw [map_sub,col,col'];decide,
    c+1,sz,key,steps,fun i => ?_⟩
  apply box_population (a:=c+1) (b:=0) (h:=child 3 c 0 (g.tag i)) (q:=q) (k:=0)
  intro y
  rw [law]
  exact (and_iff_left (show atNode q 0 0 y by simp [atNode,Nat.ModEq,Nat.mod_one])).symm

theorem Layout.data (lo : v≤r) (hi : r<b) (h : ℕ) :
    Data eq A B D (six eq D q u r h)
      (fun i => six eq D q u (r+1) (child q r h i)) (g.groups (b-(r+1))) := by
  constructor
  · intro i
    unfold nonnegative six byColour
    simp
  · exact byColour_right eq D _ _ _ _ _
  · exact byColour_right eq D _ _ _ _ _
  · exact byColour_right eq D _ _ _ _ _
  · exact byColour_right eq D _ _ _ _ _
  · exact byColour_right eq D _ _ _ _ _
  · intro t i l new x y
    have rel := g.released lo hi new (fun o => child q r h (if o then y else x))
      (siblings.kids h (fun o : Bool => if o then y else x))
    have swap : (fun o : Bool => six eq D q u (r+1) (child q r h (if o then y else x))) =
        (fun o : Bool => if o then six eq D q u (r+1) (child q r h y)
          else six eq D q u (r+1) (child q r h x)) := by funext o;cases o <;> rfl
    rw [swap] at rel
    exact rel
  · rintro ⟨s,t,d,m,k|k⟩
    · exact g.rows_at hi d m 1 k _ (by decide)
    exact g.rows_at hi d m 3 k _ (by decide)
  rintro ⟨s,t,d,m,k⟩
  exact g.rows_at hi d m 2 k _ (by decide)

end OrderFour.Ternary
