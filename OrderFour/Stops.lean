import OrderFour.Intersection

/- A node with no fixed or uniform next digit cannot be cut further
by a second initial reading. This is the non-refinement step of §7.
The hypotheses concern ordinary one-axis marginal counts. -/
set_option autoImplicit false
namespace OrderFour.Histories

variable {p q u v k : ℕ}
variable {M : Word p → Word q → ℕ} {H : Trace p → Trace q → Prop}

def Stuck (A : Word p → ℕ) (a : Trace p) : Prop :=
  (∀ i, ¬ Concentrated A (digits a) i) ∧
    ¬ (∀ i j : Fin p, A (i::digits a) = A (j::digits a))

def SameChildren (M : Word p → Word q → ℕ) (H : Trace p → Trace q → Prop) : Prop :=
  ∀ {a b y}, H a b → Before y b → (∀ i, H ((i,true)::a) y) →
    ∀ i j : Fin p, M (i::digits a) (digits b) = M (j::digits a) (digits b)

theorem Readings.leftConsistent (r : Readings p q u v k M H)
    {a b x y} (h : H a b) (h' : H x y) (ha : Before a x)
    {z : Word q} (hb : digits b <:+ z) (hy : digits y <:+ z) :
    a <:+ x := by
  have pos : ∀ {a b}, H a b → 0 < M (digits a) (digits b) := by
    intro a b hh
    rw [r.node hh]
    exact r.pos _ _
  have strict : Strict M H (x.length + z.length) := by
    intro a a' b b' h1 h2 e f _ _ _
    rw [(r.intersection h1 h2 e f).2.2]
    exact r.pos _ _
  exact r.left.consistentAt pos strict r.hp h' h ha hy hb le_rfl

theorem Readings.rightConsistent (r : Readings p q u v k M H)
    {a b x y} (h : H a b) (h' : H x y) (hb : Before b y)
    {z : Word p} (ha : digits a <:+ z) (hx : digits x <:+ z) :
    b <:+ y := by
  have pos : ∀ {b a}, H a b → 0 < M (digits a) (digits b) := by
    intro b a hh
    rw [r.node hh]
    exact r.pos _ _
  have strict : Strict (fun y x => M x y) (fun b a => H a b)
      (y.length + z.length) := by
    intro b b' a a' h1 h2 e f _ _ _
    change 0 < M (digits a) (digits b)
    rw [(r.intersection h2 h1 f e).2.2]
    exact r.pos _ _
  exact r.right.consistentAt pos strict (by have := r.hq; omega) h' h hb hx ha le_rfl

theorem Readings.leftSame (r : Readings p q u v k M H) : SameChildren M H := by
  intro a b y h hy active i j
  have test (l : Fin p) := (r.intersection (active l) h
    (before_tag (List.suffix_cons _ _)) hy).2.2
  simpa only [digits_cons,weight] using (test i).trans (test j).symm

theorem Readings.rightSame (r : Readings p q u v k M H) :
    SameChildren (fun y x => M x y) (fun b a => H a b) := by
  intro b a x h hx active i j
  have test (l : Fin q) := (r.intersection h (active l) hx
    (before_tag (List.suffix_cons _ _))).2.2
  simpa only [digits_cons,weight] using (test i).trans (test j).symm

private theorem lookBack (ax : Axis p q u M H) (sc : SameChildren M H)
    {a b x y} (h : H a b) (h' : H x y)
    (st : Stuck (fun w => M w (digits b)) a)
    (past : a <:+ x) (lt : a.length < x.length) :
    ∃ t, t <:+ y ∧ H a t ∧ ¬Before t b := by
  obtain ⟨w,rfl⟩ := past
  cases w using List.reverseRecOn with
  | nil => simp at lt
  | append_singleton w e =>
    obtain ⟨i,s⟩ := e
    have sub : (i,s)::a <:+ w ++ [(i,s)] ++ a := ⟨w,by simp⟩
    obtain ⟨t,ht,hat,act,sk⟩ := ax.prior h' sub
    refine ⟨t,ht,hat,fun le => ?_⟩
    cases s with
    | true => exact st.2 (sc h le (act rfl))
    | false => exact st.1 i (sk rfl _ le)

private theorem limited (ax : Axis p q u M H) (ay : Axis q p v (fun y x => M x y)
      (fun b a => H a b)) (sc : SameChildren M H)
    (sd : SameChildren (fun y x => M x y) (fun b a => H a b))
    (cx : ∀ {a b x y}, H a b → H x y → Before a x →
      ∀ {z}, digits b <:+ z → digits y <:+ z → a <:+ x)
    (cy : ∀ {a b x y}, H a b → H x y → Before b y →
      ∀ {z}, digits a <:+ z → digits x <:+ z → b <:+ y)
    {a b x y} (h : H a b) (h' : H x y)
    (sa : Stuck (fun w => M w (digits b)) a)
    (sb : Stuck (fun w => M (digits a) w) b)
    {i j} (ai : digits a <:+ i) (xi : digits x <:+ i)
    (bj : digits b <:+ j) (yj : digits y <:+ j) : x <:+ a := by
  rcases le_or_gt x.length a.length with le|gt
  · exact cx h' h (suffix_order xi ai (by simp [le])) yj bj
  have ax' := cx h h' (suffix_order ai xi (by simp [gt.le])) bj yj
  obtain ⟨t,ht,hat,nt⟩ := lookBack ax sc h h' sa ax' gt
  have tj := (before_tag ht).trans yj
  have lt : b.length < t.length := by
    by_contra! hle
    exact nt (suffix_order tj bj (by simp [hle]))
  have bsub := cy h hat (suffix_order bj tj (by simp [lt.le])) ai ai
  obtain ⟨_,hu,_,nu⟩ := lookBack ay sd h hat sb bsub lt
  exact (nu (before_tag hu)).elim

/-- Every other history containing an object of the stuck node
uses shorter or equal prefixes in both directions, with the same
flags. Hence it contains the entire node. -/
theorem Readings.terminal (r : Readings p q u v k M H)
    {a b x y} (h : H a b) (h' : H x y)
    (sa : Stuck (fun w => M w (digits b)) a)
    (sb : Stuck (fun w => M (digits a) w) b)
    {i j} (ai : digits a <:+ i) (xi : digits x <:+ i)
    (bj : digits b <:+ j) (yj : digits y <:+ j) :
    x <:+ a ∧ y <:+ b := by
  exact ⟨limited r.left r.right r.leftSame r.rightSame r.leftConsistent r.rightConsistent
      h h' sa sb ai xi bj yj,
    limited r.right r.left r.rightSame r.leftSame r.rightConsistent r.leftConsistent
      h h' sb sa bj yj ai xi⟩

end OrderFour.Histories
