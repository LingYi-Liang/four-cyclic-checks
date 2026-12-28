import OrderFour.Intersection

/- A direct proof of the common-target corollary. At the first
conflicting letter on either tree, the parents on the other axis
would already have to be incompatible. Looking back at one such
parent leads to a contradiction on the other axis. -/
set_option autoImplicit false
namespace OrderFour.Histories

variable {p q u v k : ℕ}
variable {M : Word p → Word q → ℕ} {H : Trace p → Trace q → Prop}

def Compatible (a b : Word p) : Prop := a <:+ b ∨ b <:+ a

def Pass (T : Word p → Fin p) (a : Trace p) : Prop :=
  ∀ {i w}, (i,true)::w <:+ a → T (digits w) = i

theorem Pass.shorten {T : Word p → Fin p} {a b : Trace p}
    (h : Pass T a) (s : b <:+ a) : Pass T b :=
  fun hz => h (hz.trans s)

private theorem compareBelow {a b c d : Word p}
    (h : Compatible a b) (ca : c <:+ a) (db : d <:+ b) : Compatible c d := by
  have t {z : Word p} (cz : c <:+ z) (dz : d <:+ z) : Compatible c d := by
    rcases Nat.le_total c.length d.length with hn|hn
    · exact Or.inl (suffix_order cz dz hn)
    · exact Or.inr (suffix_order dz cz hn)
  exact h.elim (fun l => t (ca.trans l) db) (fun l => t ca (db.trans l))

private theorem mismatch {a b : Word p} (h : ¬Compatible a b) :
    ∃ (w : Word p) (i j : Fin p), i ≠ j ∧ i::w <:+ a ∧ j::w <:+ b := by
  induction a with
  | nil => exact (h (Or.inl List.nil_suffix)).elim
  | cons i a ih =>
    by_cases ha : Compatible a b
    · rcases ha with ab|ba
      · obtain ⟨l,rfl⟩ := ab
        cases l using List.reverseRecOn with
        | nil =>
          exact (h (Or.inr (by simpa only [List.nil_append] using (List.suffix_cons i a)))).elim
        | append_singleton l j =>
          have e : j::a <:+ l ++ [j] ++ a := ⟨l,by simp⟩
          have ne : i ≠ j := by
            intro he
            subst j
            exact h (Or.inl e)
          exact ⟨a,i,j,ne,List.suffix_rfl,e⟩
      · exact (h (Or.inr (ba.trans (List.suffix_cons _ _)))).elim
    · obtain ⟨w,j,k,ne,hj,hk⟩ := ih ha
      exact ⟨w,j,k,ne,hj.trans (List.suffix_cons _ _),hk⟩

/-- Conditions assembled directly from the intersection theorem. -/
structure Support (p q u : ℕ) (M : Word p → Word q → ℕ)
    (H : Trace p → Trace q → Prop) : Prop where
  ax : Axis p q u M H
  hp : 2 ≤ p
  pos : ∀ {a b}, H a b → 0 < M (digits a) (digits b)
  cross : ∀ n, Strict M H n

private theorem twoSkips {a b : Trace p} {x y : Trace q} {i j : Fin p}
    (ht : digits a = digits b) (ne : i ≠ j) (le : Before x y)
    (pos : 0 < M (digits b) (digits y))
    (sx : ∀ z, digits x <:+ z → Concentrated (fun w => M w z) (digits a) i)
    (sy : ∀ z, digits y <:+ z → Concentrated (fun w => M w z) (digits b) j) :
    False := by
  have l := (sx _ le).2 j ne.symm
  rw [ht,(sy _ List.suffix_rfl).1] at l
  exact pos.ne' l

private theorem compareStep (S : Support p q u M H)
    {T : Word p → Fin p} {a b : Trace p} {x y : Trace q} {i j : Fin p} {s t : Bool}
    (ha : H a x) (hb : H b y) (he : digits a = digits b) (ne : i ≠ j)
    (pa : s = true → T (digits a) = i) (pb : t = true → T (digits b) = j)
    (aa : s = true → ∀ l, H ((l,true)::a) x)
    (sa : s = false → ∀ z, digits x <:+ z → Concentrated (fun w => M w z) (digits a) i)
    (ab : t = true → ∀ l, H ((l,true)::b) y)
    (sb : t = false → ∀ z, digits y <:+ z → Concentrated (fun w => M w z) (digits b) j)
    (xy : Compatible (digits x) (digits y)) : False := by
  cases s <;> cases t
  · rcases xy with l|l
    · exact twoSkips he ne l (S.pos hb) (sa rfl) (sb rfl)
    · exact twoSkips he.symm ne.symm l (S.pos ha) (sb rfl) (sa rfl)
  · exact noConflict S.pos (S.cross _) S.hp ha he.symm (Or.symm xy) le_rfl (ab rfl) (sa rfl)
  · exact noConflict S.pos (S.cross _) S.hp hb he xy le_rfl (aa rfl) (sb rfl)
  · exact ne ((pa rfl).symm.trans ((congrArg T he).trans (pb rfl)))

/-- If one pair of target paths disagrees, one can retreat to a
history in the first reading with compatible words on this axis
but incompatible words on the opposite axis. -/
theorem Support.retreat (S : Support p q u M H) {T : Word p → Fin p}
    {a x b y} (h : H a b) (h' : H x y) (pa : Pass T a) (px : Pass T x)
    (bad : ¬Compatible (digits a) (digits x)) :
    ∃ w r, H w r ∧ Before w x ∧ r <:+ b ∧ ¬Compatible (digits r) (digits y) := by
  obtain ⟨d,i,j,ne,hi,hj⟩ := mismatch bad
  obtain ⟨w,s,hw,ls⟩ := findLetter hi
  obtain ⟨l,t,hl,lt⟩ := findLetter hj
  obtain ⟨r,hr,hwr,aw,sw⟩ := S.ax.prior h ls
  obtain ⟨z,hz,hlz,al,sl⟩ := S.ax.prior h' lt
  have pre : Before w x := by
    change digits w <:+ digits x
    rw [hw]
    exact (List.suffix_cons j d).trans hj
  refine ⟨w,r,hwr,pre,hr,fun ok => ?_⟩
  apply compareStep S (T:=T) hwr hlz (hw.trans hl.symm) ne _ _ aw sw al sl
    (compareBelow ok List.suffix_rfl (before_tag hz))
  · intro e
    subst s
    exact pa ls
  · intro e
    subst t
    exact px lt

theorem Support.compatible (S : Support p q u M H)
    (R : Support q p v (fun y x => M x y) (fun b a => H a b))
    {T : Word p → Fin p} {D : Word q → Fin q}
    {a x b y} (h : H a b) (h' : H x y) (pa : Pass T a) (px : Pass T x)
    (pb : Pass D b) (py : Pass D y) : Compatible (digits a) (digits x) := by
  by_contra bad
  obtain ⟨w,r,hwr,wx,rb,ry⟩ := S.retreat h h' pa px bad
  obtain ⟨_,_,_,_,tw,tx⟩ := R.retreat hwr h' (pb.shorten rb) py ry
  exact tx (Or.inl ((before_tag tw).trans wx))

theorem Readings.common (r : Readings p q u v k M H)
    {T : Word p → Fin p} {D : Word q → Fin q}
    {a x b y} (h : H a b) (h' : H x y) (pa : Pass T a) (px : Pass T x)
    (pb : Pass D b) (py : Pass D y) :
    Compatible (digits a) (digits x) ∧ Compatible (digits b) (digits y) := by
  have L : Support p q u M H := by
    refine ⟨r.left,r.hp,?_,?_⟩
    · intro a b h
      rw [r.node h]
      exact r.pos _ _
    · intro n a a' b b' hl hr e f _ _ _
      rw [(r.intersection hl hr e f).2.2]
      exact r.pos _ _
  have R : Support q p v (fun j i => M i j) (fun b a => H a b) := by
    refine ⟨r.right,by have := r.hq; omega,?_,?_⟩
    · intro b a h
      rw [r.node h]
      exact r.pos _ _
    · intro n b b' a a' hl hr e f _ _ _
      change 0 < M (digits a) (digits b)
      rw [(r.intersection hr hl f e).2.2]
      exact r.pos _ _
  exact ⟨L.compatible R h h' pa px pb py,R.compatible L h h' pb py pa px⟩


/-- Two nodes reached under the same targets have a nonempty
joint population. No distribution on the targets is used. -/
theorem Readings.meet (r : Readings p q u v k M H)
    {T : Word p → Fin p} {D : Word q → Fin q}
    {a x b y} (h : H a b) (h' : H x y) (pa : Pass T a) (px : Pass T x)
    (pb : Pass D b) (py : Pass D y) :
    ∃ i j, digits a <:+ i ∧ digits x <:+ i ∧ digits b <:+ j ∧ digits y <:+ j ∧
      0 < M i j := by
  obtain ⟨ca,cb⟩ := r.common h h' pa px pb py
  rcases ca with ax|xa <;> rcases cb with by'|yb
  · refine ⟨_,_,ax,List.suffix_rfl,by',List.suffix_rfl,?_⟩
    rw [r.node h']
    exact r.pos _ _
  · refine ⟨_,_,ax,List.suffix_rfl,List.suffix_rfl,yb,?_⟩
    rw [(r.intersection h' h ax yb).2.2]
    exact r.pos _ _
  · refine ⟨_,_,List.suffix_rfl,xa,by',List.suffix_rfl,?_⟩
    rw [(r.intersection h h' xa by').2.2]
    exact r.pos _ _
  · refine ⟨_,_,List.suffix_rfl,xa,List.suffix_rfl,yb,?_⟩
    rw [r.node h]
    exact r.pos _ _

end OrderFour.Histories
