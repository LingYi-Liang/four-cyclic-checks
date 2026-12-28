import OrderFour.Grid
import Mathlib.Data.List.Infix

/- Prefixes are stored in reverse order. A physical digit and its decision
(select = true) are stored together. Thus a shorter prefix is a list suffix.
The public input records the local data of the readings, not the intersection
formula or consistency between distinct readings. -/
set_option autoImplicit false
namespace OrderFour.Histories

abbrev Word (p : ℕ) := List (Fin p)
abbrev Trace (p : ℕ) := List (Fin p × Bool)

variable {p q u v k : ℕ}

def digits (a : Trace p) : Word p := a.map Prod.fst

def weight : Trace p → ℕ
  | [] => 0
  | (_, b) :: a => weight a + if b then 1 else 0

@[simp] theorem digits_cons (i : Fin p) (s : Bool) (a : Trace p) :
    digits ((i,s)::a) = i::digits a := rfl

@[simp] theorem digits_length (a : Trace p) : (digits a).length = a.length :=
  List.length_map Prod.fst

abbrev Before (a b : Trace p) := digits a <:+ digits b

theorem before_le {a b : Trace p} (h : Before a b) : a.length ≤ b.length := by
  simpa only [digits_length] using h.length_le

theorem before_tag {a b : Trace p} (h : a <:+ b) : Before a b :=
  List.IsSuffix.map Prod.fst h

theorem before_tail {a b : Trace p} {i : Fin p} {s : Bool}
    (h : Before a ((i,s)::b)) (lt : a.length < ((i,s)::b).length) : Before a b := by
  rcases List.suffix_cons_iff.mp (show digits a <:+ i :: digits b from h) with e|l
  · have := congrArg List.length e
    simp only [digits_length, List.length_cons] at this lt
    omega
  · exact l

theorem weight_le {a b : Trace p} (h : a <:+ b) : weight a ≤ weight b := by
  induction b with
  | nil => rw [h.eq_of_length_le (Nat.zero_le _)]
  | cons v b ih =>
    rcases List.suffix_cons_iff.mp h with rfl|l
    · exact le_rfl
    · obtain ⟨i,s⟩ := v
      rw [weight]
      exact (ih l).trans (Nat.le_add_right _ _)

theorem suffix_order {a b c : List (Fin p)} (x : a <:+ c) (y : b <:+ c)
    (l : a.length ≤ b.length) : a <:+ b := by
  rw [List.suffix_iff_eq_drop] at x y ⊢
  rw [x, y]
  simp only [List.length_drop, List.drop_drop]
  congr 1
  omega

/-- Counts on a single digit tree after the other targets are fixed. -/
structure Conditional (p : ℕ) where
  count : Word p → ℕ
  step : ∀ w, (∀ i, count w = p * count (i::w)) ∨
    ∃ z, ∀ i, count (i::w) = if z = i then count w else 0

def Concentrated (A : Word p → ℕ) (w : Word p) (i : Fin p) : Prop :=
  A (i::w) = A w ∧ ∀ j, j ≠ i → A (j::w) = 0

/-- The availability of the one-axis conditional trees at one reached
node, with a unit multiplicity in characteristic p. -/
structure Samples (p : ℕ) (base : Trace p) (u : ℕ) (A : Word p → ℕ) where
  size : ℕ
  tree : Fin size → Conditional p
  copies : ℕ
  cop : Nat.Coprime p copies
  total : ∀ i, (tree i).count (digits base) = p^(u - weight base)
  reproduce : ∀ z, digits base <:+ z →
    (∑ i, (tree i).count z) = copies * A z

/-- A member of a sample cannot contribute to an empty bucket. -/
theorem Samples.empty {base : Trace p} {A : Word p → ℕ}
    (s : Samples p base u A) {z : Word p} (h : digits base <:+ z) (e : A z = 0)
    (i : Fin s.size) : (s.tree i).count z = 0 := by
  have H := s.reproduce z h
  rw [e,mul_zero] at H
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp H i
    (Finset.mem_univ _)

/-- All extra skips up to the test prefix have to be fixed in the
restricted population. -/
def Forced (A : Word p → ℕ) (a : Trace p) : Prop :=
  ∀ (w : Trace p) (i : Fin p), (i,false)::w <:+ a →
      Concentrated A (digits w) i

private theorem Conditional.divStep (T : Conditional p) {w : Word p} {h : ℕ}
    (hp : 0 < p) (h1 : 0 < h) (div : p^h ∣ T.count w) (i : Fin p) :
    p^(h-1) ∣ T.count (i::w) := by
  rcases T.step w with eq|⟨z,hz⟩
  · rw [eq i, show h = h-1+1 by omega, pow_succ'] at div
    exact Nat.dvd_of_mul_dvd_mul_left hp div
  · rw [hz]
    split
    · exact (Nat.pow_dvd_pow p (by omega : h-1 ≤ h)).trans div
    · exact dvd_zero _

private theorem Conditional.one (T : Conditional p) {w : Word p} {i : Fin p}
    (other : ∀ j, j ≠ i → T.count (j::w) = 0) (hp : 2 ≤ p) :
    T.count (i::w) = T.count w := by
  have ex : ∃ j : Fin p, j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1,by omega⟩,fun h => by have := congrArg Fin.val h; simp [hi] at this⟩
    · exact ⟨⟨0,by omega⟩,fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  rcases T.step w with eq|⟨z,hz⟩
  · obtain ⟨j,hj⟩ := ex
    have zw := eq j
    rw [other j hj,mul_zero] at zw
    have := eq i
    rw [zw] at this
    have ep := (Nat.mul_eq_zero.mp this.symm).resolve_left (by omega : p ≠ 0)
    exact ep.trans zw.symm
  · by_cases h : z = i
    · rw [hz i,if_pos h]
    · have e := other z h
      rw [hz, if_pos rfl] at e
      rw [hz,if_neg h,e]

theorem Samples.power {base a : Trace p} {A : Word p → ℕ}
    (s : Samples p base u A) (hp : 2 ≤ p) (sub : base <:+ a)
    (hu : weight a ≤ u) (fixed : Forced A a)
    (z : Fin s.size) : p^(u - weight a) ∣ (s.tree z).count (digits a) := by
  induction a with
  | nil =>
    have e := sub.eq_of_length_le (Nat.zero_le _)
    simpa only [e] using (dvd_of_eq (s.total z).symm)
  | cons h a ih =>
    rcases List.suffix_cons_iff.mp sub with eq|l
    · simpa only [eq] using (dvd_of_eq (s.total z).symm)
    obtain ⟨i,b⟩ := h
    have f : Forced A a :=
      fun t v s' => fixed t v (s'.trans (List.suffix_cons _ a))
    have bd : weight a ≤ u := (weight_le (List.suffix_cons (i,b) a)).trans hu
    have div := ih l bd f
    cases b with
    | false =>
      have other : ∀ j, j ≠ i → (s.tree z).count (j::digits a) = 0 :=
        fun j hj => s.empty ((before_tag l).trans (List.suffix_cons j (digits a)))
          ((fixed a i List.suffix_rfl).2 j hj) z
      rw [digits_cons, (s.tree z).one other hp]
      simpa only [weight, Bool.false_eq_true, if_false, Nat.add_zero] using div
    | true =>
      rw [weight, if_pos rfl] at hu ⊢
      rw [digits_cons, ← Nat.sub_sub]
      exact (s.tree z).divStep (by omega) (by omega) div i

theorem Samples.congruence {base a : Trace p} {A : Word p → ℕ}
    (s : Samples p base u A) (hp : 2 ≤ p) (sub : base <:+ a)
    (hu : weight a ≤ u) (fixed : Forced A a) (i j : Fin p) :
    A (i::digits a) ≡ A (j::digits a) [MOD p^(u-weight a)] := by
  apply OrderFour.Grid.recover Finset.univ
    (fun z => (s.tree z).count (i::digits a)) (fun z => (s.tree z).count (j::digits a))
    _ s.copies _ _ (s.cop.pow_left _)
    (s.reproduce _ ((before_tag sub).trans (List.suffix_cons i _)))
    (s.reproduce _ ((before_tag sub).trans (List.suffix_cons j _)))
  intro z _
  have hd := s.power hp sub hu fixed z
  rcases (s.tree z).step (digits a) with eq|⟨c,hc⟩
  · have e := (eq i).symm.trans (eq j)
    rw [Nat.mul_left_cancel (by omega : p > 0) e]
  · have h : ∀ l, (s.tree z).count (l::digits a) ≡ 0 [MOD p^(u-weight a)] := by
      intro l
      rw [hc l, Nat.modEq_zero_iff_dvd]
      split
      · exact hd
      · exact dvd_zero _
    exact (h i).trans (h j).symm

/-- Local information for the first coordinate in a family of readings.
A trace records exactly the steps read up to its node. To look back at
a given step, retain the other prefix as it was at its parent. -/
structure Axis (p q u : ℕ) (M : Word p → Word q → ℕ) (H : Trace p → Trace q → Prop) : Prop where
  maxSteps : ∀ {a b}, H a b → weight a ≤ u
  childSum : ∀ a b, (∑ i : Fin p, M (i::a) b) = M a b
  continuation : ∀ {a b}, H a b → Nonempty (Samples p a u (fun z => M z (digits b)))
  prior : ∀ {a b w i s}, H a b → ((i,s)::w) <:+ a →
    ∃ r, r <:+ b ∧ H w r ∧
      (s = true → ∀ j, H ((j,true)::w) r) ∧
      (s = false → ∀ z, digits r <:+ z → Concentrated (fun l => M l z) (digits w) i)

variable {M : Word p → Word q → ℕ} {H : Trace p → Trace q → Prop}

theorem Axis.force (A : Axis p q u M H) {a : Trace p} {b : Trace q} (hab : H a b)
    {f : Trace q} (l : Before b f) : Forced (fun z => M z (digits f)) a := by
  intro w i hw
  obtain ⟨r,hr,_,_,sk⟩ := A.prior hab hw
  exact sk rfl (digits f) ((before_tag hr).trans l)

/-- Two histories meet at the longer word on each coordinate. -/
def Strict (M : Word p → Word q → ℕ) (H : Trace p → Trace q → Prop) (n : ℕ) : Prop :=
  ∀ {a a' b b'}, H a b' → H a' b →
    Before a' a → Before b' b → a'.length < a.length → b'.length < b.length →
    a.length + b.length ≤ n → 0 < M (digits a) (digits b)

theorem noConflict
    (pos : ∀ {a b}, H a b → 0 < M (digits a) (digits b))
    {n : ℕ} (cross : Strict M H n) (hp : 2 ≤ p)
    {a x : Trace p} {b y : Trace q} {i : Fin p}
    (hy : H x y) (ht : digits a = digits x)
    (lb : Before b y ∨ Before y b) (bd : a.length + 1 + y.length ≤ n)
    (active : ∀ j, H ((j,true)::a) b)
    (skip : ∀ z, digits y <:+ z → Concentrated (fun l => M l z) (digits x) i) :
    False := by
  have ex : ∃ j : Fin p, j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1,by omega⟩,fun h => by have := congrArg Fin.val h; simp [hi] at this⟩
    · exact ⟨⟨0,by omega⟩,fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  obtain ⟨j,hj⟩ := ex
  by_cases already : Before y b
  · have h := pos (active j)
    rw [digits_cons,ht] at h
    exact (Nat.ne_of_gt h) ((skip (digits b) already).2 j hj)
  have hyb := lb.resolve_right already
  have sy : b.length < y.length := by
    by_contra! nlt
    apply already
    change digits y <:+ digits b
    rw [hyb.eq_of_length_le (by simpa only [digits_length] using nlt)]
  have la : a.length = x.length := by
    simpa only [digits_length] using congrArg List.length ht
  have h := cross (active j) hy (by
    change digits x <:+ j::digits a
    rw [ht]
    exact List.suffix_cons _ _) hyb (by simp only [List.length_cons]; omega) sy
    (by simpa only [List.length_cons] using bd)
  rw [digits_cons,ht] at h
  exact (Nat.ne_of_gt h) ((skip _ List.suffix_rfl).2 j hj)

theorem findLetter {i : Fin p} {w : Word p} {a : Trace p}
    (s : i::w <:+ digits a) :
    ∃ (z : Trace p) (b : Bool), digits z = w ∧ (i,b)::z <:+ a := by
  induction a with
  | nil => have h := s.length_le; simp [digits] at h
  | cons e a ih =>
    obtain ⟨j,b⟩ := e
    rw [digits_cons, List.suffix_cons_iff] at s
    rcases s with eq|u
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨a,b,rfl,List.suffix_rfl⟩
    · obtain ⟨z,t,hz,hs⟩ := ih u
      exact ⟨z,t,hz,hs.trans (List.suffix_cons _ _)⟩

theorem Axis.consistentAt (A : Axis p q u M H)
    (pos : ∀ {a b}, H a b → 0 < M (digits a) (digits b))
    {n : ℕ} (cross : Strict M H n) (hp : 2 ≤ p)
    {a a' b b'} (ha : H a b') (hb : H a' b)
    (xa : Before a' a) {t : Word q} (xb : digits b' <:+ t) (yb : digits b <:+ t)
    (bd : a.length + t.length ≤ n) :
    a' <:+ a := by
  suffices check : ∀ z : Trace p, z <:+ a' → z <:+ a from check a' List.suffix_rfl
  intro z
  induction z with
  | nil => exact fun _ => List.nil_suffix
  | cons e z ih =>
    obtain ⟨i,s⟩ := e
    intro le
    have lz := (List.suffix_cons _ _).trans le
    have dig : i::digits z <:+ digits a := (before_tag le).trans xa
    obtain ⟨w,t,hw,lt⟩ := findLetter dig
    obtain ⟨r,hr,hwr,ar,sr⟩ := A.prior ha lt
    obtain ⟨v,hv,hzv,av,sv⟩ := A.prior hb le
    have vr : Before r v ∨ Before v r := by
      have rb := (before_tag hr).trans xb
      have vb := (before_tag hv).trans yb
      rcases Nat.le_total (digits r).length (digits v).length with u|u
      · exact Or.inl (suffix_order rb vb u)
      · exact Or.inr (suffix_order vb rb u)
    have len : w.length + 1 ≤ a.length := by simpa using lt.length_le
    have dz : w.length = z.length := by
      simpa only [digits_length] using congrArg List.length hw
    have l1 := ((before_tag hv).trans yb).length_le
    have l2 := ((before_tag hr).trans xb).length_le
    simp only [digits_length] at l1 l2
    have same : s = t := by
      cases s <;> cases t
      · rfl
      · exact (noConflict pos cross hp hzv hw vr (by omega) (ar rfl) (sv rfl)).elim
      · exact (noConflict pos cross hp hwr hw.symm vr.symm (by omega) (av rfl) (sr rfl)).elim
      · rfl
    have t1 : w <:+ a := (List.suffix_cons _ _).trans lt
    have id : w = z := by
      rw [List.suffix_iff_eq_drop.mp t1, List.suffix_iff_eq_drop.mp (ih lz), dz]
    rwa [id,← same] at lt

theorem Axis.consistent (A : Axis p q u M H)
    (pos : ∀ {a b}, H a b → 0 < M (digits a) (digits b))
    {n : ℕ} (cross : Strict M H n) (hp : 2 ≤ p)
    {a a' b b'} (ha : H a b') (hb : H a' b)
    (xa : Before a' a) (xb : Before b' b) (bd : a.length + b.length ≤ n) :
    a' <:+ a :=
  A.consistentAt pos cross hp ha hb xa xb List.suffix_rfl (by simpa using bd)

end OrderFour.Histories
