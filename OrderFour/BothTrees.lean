import OrderFour.TernaryTree
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

variable {X Y : Type*} [NeZero q]

omit [NeZero q] in
/-- A column group at the initial q-level cannot have zero
correlation with all three anchors. At most two anchor indices
receive an increment, and one of them receives a positive one. -/
theorem no_extra (d l : ℤ) (hd : 0<d) (hl : 0<l) (w : Fin 3) (c : Fin 4)
    (base : ℂ)
    (equations : ∀ i : Fin 3, base+
      (if w=i then (3:ℂ)*d else 0)+(if c.val=i.val then (4:ℂ)*l else 0)=0) :
    False := by
  have empty : ∃ i : Fin 3, w≠i ∧ c.val≠i.val := by
    by_contra! no
    have := no 0
    have := no 1
    have := no 2
    omega
  obtain ⟨i,n,m⟩ := empty
  have z := equations i
  rw [if_neg n,if_neg m,add_zero,add_zero] at z
  have h := equations w
  rw [z,zero_add,if_pos rfl] at h
  split at h
  · have t : (3:ℤ)*d+4*l=0 := by exact_mod_cast h
    omega
  rw [add_zero] at h
  exact mul_ne_zero (by norm_num : (3:ℂ)≠0) (Int.cast_ne_zero.mpr hd.ne') h

structure ForwardTree (q : ℕ) [NeZero q] (X : Type*) where
  remaining : X → ℕ
  counts : X → Counts
  columns : X → Columns
  last : ∀ x, remaining x=0 → (counts x).h1>0 → (counts x).l1>0 →
    ∀ i j, E (columns x) i=E (columns x) j
  next : X → Fin q → X
  parts : X → Groups q
  old : ∀ x, 0<remaining x → parts x 0=columns x
  child : ∀ x, 0<remaining x → ∀ i, columns (next x i)=pool (parts x)
  down : ∀ x, 0<remaining x → ∀ i, remaining (next x i)<remaining x
  release : ∀ x, 0<remaining x → Release (counts x) (fun i => counts (next x i)) (parts x)

variable (t : ForwardTree q X)

theorem ForwardTree.locate {x} (inv : Invariant (t.counts x)) (live : Live (t.counts x) (t.columns x)) :
    ∃ y, 0<t.remaining y ∧ Winner (fun i => t.counts (t.next y i)) (t.parts y) := by
  suffices h : ∀ n, ∀ w, t.remaining w=n → Invariant (t.counts w) →
      Live (t.counts w) (t.columns w) →
      ∃ y, 0<t.remaining y ∧ Winner (fun i => t.counts (t.next y i)) (t.parts y) from
    h _ x rfl inv live
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y eq h state
    by_cases last : t.remaining y=0
    · have f := t.last y last h.positive h.odd_part
      obtain ⟨i,j,ne⟩ := state.e
      rw [f i j,sub_self,Int.zero_emod] at ne
      contradiction
    have ht := Nat.pos_of_ne_zero last
    rw [← t.old y ht] at state
    rcases (t.release y ht).move h state with win|⟨i,m,l⟩
    · exact ⟨y,ht,win⟩
    exact ih _ ((t.down y ht i).trans_eq eq) (t.next y i) rfl m (by rwa [t.child y ht])

/-- The witness is an order with both column parities, and two
q-children with unequal restricted counts of colours zero minus two.
It is enough to start the return pass at these children. -/
theorem ForwardTree.witness {x} (inv : Invariant (t.counts x))
    (live : Live (t.counts x) (t.columns x)) :
    ∃ y, 0<t.remaining y ∧ hasEven (t.parts y) ∧ hasOdd (t.parts y) ∧
      ∃ i j, let u := t.counts (t.next y i)
             let v := t.counts (t.next y j)
             (u.h0-u.l2)-(v.h0-v.l2)≠0 := by
  obtain ⟨y,p,win⟩ := t.locate inv live
  obtain ⟨i,j,diff,ne⟩ := (t.release y p).persist win
  exact ⟨y,p,win.1,win.2.1,i,j,by dsimp only;rw [diff];exact sub_ne_zero.mpr ne⟩

theorem obstruction (x : X) (d l m h : ℤ) (pd : 0<d) (pl : 0<l)
    (residue : (3*d+4*l)%4=2) (odd : m%2=1)
    (cnt : t.counts x=⟨h,d,d,l,l,l⟩) (columns : t.columns x=labels m)
    (turn : ∀ y, 0<t.remaining y → hasEven (t.parts y) → hasOdd (t.parts y) →
      ∀ i j, ∃ (r : ReturnTree Y) (v : Y),
        r.marked v ∧ r.gap v=3*m ∧
          r.mass v=((t.counts (t.next y i)).h0-(t.counts (t.next y i)).l2)-
            ((t.counts (t.next y j)).h0-(t.counts (t.next y j)).l2)) : False := by
  have init : Invariant (t.counts x) := by rw [cnt];exact initial d l h pd pl residue
  have live : Live (t.counts x) (t.columns x) := by rw [columns];exact labels_live _ _ odd
  obtain ⟨y,pos,left,right,i,j,ne⟩ := t.witness init live
  obtain ⟨r,v,hv,n,m⟩ := turn y pos left right i j
  exact r.impossible hv (by rw [m];exact ne) (by omega)

end OrderFour.Ternary
