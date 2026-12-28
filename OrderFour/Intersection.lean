import OrderFour.Histories

/- The crossing induction from Lemma 3.3 with a local counting interface.
The hypotheses of Axis, including the conditional trees used for averaging,
are supplied separately in each coordinate. -/
set_option autoImplicit false
namespace OrderFour.Histories
variable {p q u v k : ℕ}
variable {M : Word p → Word q → ℕ} {H : Trace p → Trace q → Prop}

structure Readings (p q u v k : ℕ) (M : Word p → Word q → ℕ)
    (H : Trace p → Trace q → Prop) : Prop where
  hp : 2 ≤ p
  hq : 4 < q
  hk : 0 < k
  small : k ≤ 2
  cop : Nat.Coprime p q
  left : Axis p q u M H
  right : Axis q p v (fun y x => M x y) (fun b a => H a b)
  node : ∀ {a b}, H a b → M (digits a) (digits b) = k * p^(u-weight a) * q^(v-weight b)

def Good (u v k : ℕ) (M : Word p → Word q → ℕ) (H : Trace p → Trace q → Prop)
    (n : ℕ) : Prop :=
  ∀ {a a' b b'}, H a b' → H a' b → Before a' a → Before b' b →
    a.length + b.length ≤ n →
    (a' <:+ a) ∧ (b' <:+ b) ∧
    M (digits a) (digits b) = k * p^(u-weight a) * q^(v-weight b)

variable (r : Readings p q u v k M H)
include r

theorem Readings.pos (s t : ℕ) : 0 < k * p^s * q^t :=
  Nat.mul_pos (Nat.mul_pos r.hk (Nat.pow_pos (by have := r.hp; omega)))
    (Nat.pow_pos (by have := r.hq; omega))

private theorem crossLast {n : ℕ} (ih : Good u v k M H n)
    {a a' b b'} (ha : H a b') (hb : H a' b)
    (xa : Before a' a) (xb : Before b' b)
    (la : a'.length < a.length) (lb : b'.length < b.length)
    (bd : a.length+b.length ≤ n+1) :
    M (digits a) (digits b) = k * p^(u-weight a) * q^(v-weight b) := by
  cases a with
  | nil => simp at la
  | cons e a =>
    obtain ⟨i,si⟩ := e
    cases b with
    | nil => simp at lb
    | cons f b =>
      obtain ⟨j,sj⟩ := f
      have xa0 := before_tail xa la
      have xb0 := before_tail xb lb
      obtain ⟨z,hz,haz,ax,sx⟩ := r.left.prior ha List.suffix_rfl
      obtain ⟨w,hw,hwb,ay,sy⟩ := r.right.prior hb List.suffix_rfl
      have wz : Before w a := (before_tag hw).trans xa0
      have zw : Before z b := (before_tag hz).trans xb0
      simp only [List.length_cons] at bd
      cases si with
      | false =>
        have eq := (sx rfl _ (zw.trans (List.suffix_cons j (digits b)))).1
        have hy0 := ih haz hb xa0 ((before_tag hz).trans xb) (by simp;omega)
        refine eq.trans ?_
        simpa only [weight, Bool.false_eq_true, if_false, Nat.add_zero, digits_cons] using hy0.2.2
      | true =>
        cases sj with
        | false =>
          have eq := (sy rfl _ (wz.trans (List.suffix_cons i (digits a)))).1
          have hx0 := ih ha hwb ((before_tag hw).trans xa) xb0 (by simp;omega)
          refine eq.trans ?_
          simpa only [Bool.false_eq_true,if_false,Nat.add_zero,digits_cons,weight,if_true]
            using hx0.2.2
        | true =>
          let L := fun l d => M (l::digits a) (d::digits b)
          have px : u - weight a = (u - weight ((i,true)::a))+1 := by
            have h := r.left.maxSteps ha
            simp only [weight,if_true] at h ⊢
            omega
          have py : v - weight b = (v - weight ((j,true)::b))+1 := by
            have h := r.right.maxSteps hb
            simp only [weight,if_true] at h ⊢
            omega
          have rx (l : Fin p) := ih (ax rfl l) hwb
            (wz.trans (List.suffix_cons l _)) zw (by simp;omega)
          have ry (d : Fin q) := ih haz (ay rfl d) wz
            (zw.trans (List.suffix_cons d _)) (by simp;omega)
          refine OrderFour.Grid.crossing (by have := r.hp; omega) r.hq r.cop r.small
            (u-weight ((i,true)::a)) (v-weight ((j,true)::b)) L ?_ ?_ ?_ ?_ i j
          · intro l
            unfold L
            rw [r.right.childSum, ← py]
            simpa only [digits_cons, weight] using (rx l).2.2
          · intro d
            unfold L
            rw [r.left.childSum, ← px]
            simpa only [digits_cons,weight] using (ry d).2.2
          · intro l d d'
            obtain ⟨samples⟩ := r.right.continuation (ax rfl l)
            rw [← py]
            exact samples.congruence (by have := r.hq; omega) (rx l).2.1
              (r.right.maxSteps hwb)
              (r.right.force hwb (before_tag (rx l).1)) d d'
          · intro d l l'
            obtain ⟨samples⟩ := r.left.continuation (ay rfl d)
            rw [← px]
            exact samples.congruence r.hp (ry d).1 (r.left.maxSteps haz)
              (r.left.force haz (before_tag (ry d).2.1)) l l'

private theorem closeLevel {n : ℕ} (cross : Strict M H n)
    (counts : ∀ {a a' b b'}, H a b' → H a' b →
      Before a' a → Before b' b → a'.length < a.length → b'.length < b.length →
      a.length + b.length ≤ n →
      M (digits a) (digits b) = k * p^(u-weight a) * q^(v-weight b)) :
    Good u v k M H n := by
  have pos : ∀ {a b}, H a b → 0 < M (digits a) (digits b) := by
    intro a b h
    rw [r.node h]
    exact r.pos _ _
  have rev : Strict (fun y x => M x y) (fun b a => H a b) n := by
    intro b b' a a' hb ha xb xa lb la len
    exact cross ha hb xa xb la lb (by omega)
  intro a a' b b' ha hb xa xb bd
  have l := r.left.consistent pos cross r.hp ha hb xa xb bd
  have t := r.right.consistent (by intro b a h; exact pos h) rev
      (by have := r.hq; omega) hb ha xb xa (by omega)
  refine ⟨l,t,?_⟩
  rcases lt_or_eq_of_le l.length_le with la|la
  · rcases lt_or_eq_of_le t.length_le with lb|lb
    · exact counts ha hb xa xb la lb bd
    · rw [← t.eq_of_length lb]
      exact r.node ha
  · rw [← l.eq_of_length la]
    exact r.node hb

theorem Readings.good (n : ℕ) : Good u v k M H n := by
  induction n with
  | zero =>
    apply closeLevel r
    · intro a a' b b' _ _ _ _ _ _ _; omega
    · intro a a' b b' _ _ _ _ _ _ _; omega
  | succ n ih =>
    apply closeLevel r
    · intro a a' b b' ha hb xa xb la lb bd
      rw [crossLast r ih ha hb xa xb la lb bd]
      exact r.pos _ _
    · exact fun ha hb xa xb la lb bd => crossLast r ih ha hb xa xb la lb bd

/-- Overlapping histories have identical decisions on their common
prefixes. Each of the two words may come from a different reading. -/
theorem Readings.intersection {a a' b b'} (ha : H a b') (hb : H a' b)
    (xa : Before a' a) (xb : Before b' b) :
    (a' <:+ a) ∧ (b' <:+ b) ∧
    M (digits a) (digits b) = k * p^(u-weight a) * q^(v-weight b) :=
  r.good (a.length+b.length) ha hb xa xb le_rfl

end OrderFour.Histories
