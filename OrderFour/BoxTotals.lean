import OrderFour.ResidueFace
import OrderFour.SlotOrder
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}


variable {I J : Type} {n : ℕ} {u : I → ℕ} {v : J → ℕ}

def boxAt (q a b h k : ℕ) (x : ZMod N) :=
  atNode 3 a h x ∧ atNode q b k x

def markedBox (eq : N=4*M) (q a b h k : ℕ) (c : Fin 4) (x : ZMod N) :=
  boxAt q a b h k x ∧ (colour eq x).val=c.val

def totalAt (A : Finset (ZMod N)) (q a b h k : ℕ) : ℤ :=
  ((A.filter (fun x => boxAt q a b h k x)).card:ℤ)

def byColour (eq : N=4*M) (A : Finset (ZMod N)) (q a b h k : ℕ) (c : Fin 4) : ℤ :=
  ((A.filter (fun x => markedBox eq q a b h k c x)).card:ℤ)

omit [NeZero N] in
theorem in_box {c : Fin 4} (pos : byColour eq A q a b h k c≠0) :
    ∃ x ∈ A, (atNode 3 a h x ∧ atNode q b k x) ∧ colour eq x=(c.val:ZMod 4) := by
  have t : (A.filter (markedBox eq q a b h k c)).Nonempty := by
    by_contra no
    simp [byColour,not_nonempty_iff_eq_empty.mp no] at pos
  obtain ⟨x,hx⟩ := t
  obtain ⟨m,loc,cc⟩ := mem_filter.mp hx
  exact ⟨x,m,loc,by rw [← cc,ZMod.natCast_zmod_val]⟩

omit [NeZero N] in
theorem total_member (pos : totalAt A q a b h k≠0) : ∃ x ∈ A, boxAt q a b h k x := by
  have t : (A.filter (boxAt q a b h k)).Nonempty := by
    by_contra no
    simp [totalAt,not_nonempty_iff_eq_empty.mp no] at pos
  obtain ⟨x,hx⟩ := t
  exact ⟨x,mem_filter.mp hx⟩

omit [NeZero N] in
theorem box_population {t : ZMod n} (law : ∀ x : ZMod N,
    (x.val:ZMod n)=t ↔ atNode 3 a h x ∧ atNode q b k x) :
    population eq A t=byColour eq A q a b h k := by
  funext i
  unfold population byColour
  congr 2
  ext x
  rw [mem_filter,mem_filter,law]
  rfl

omit [NeZero N] in
theorem box_raw {t : ZMod n} (law : ∀ x : ZMod N,
    (x.val:ZMod n)=t ↔ atNode 3 a h x ∧ atNode q b k x) :
    rawCount A t=totalAt A q a b h k := by
  unfold rawCount totalAt
  congr 2
  ext x
  rw [mem_filter,mem_filter,law]
  rfl

omit [NeZero N] in
theorem tally_kids [NeZero p] (a h) (S : Finset (ZMod N)) (f : ZMod N → Prop) :
    ∑ i : Fin p, (((S.filter fun x => f x ∧ atNode p (a+1) (child p a h i) x).card):ℤ)=
      ((S.filter fun x => f x ∧ atNode p a h x).card:ℤ) := by
  let D := S.filter fun x => f x ∧ atNode p a h x
  have sum := card_eq_sum_card_fiberwise (s:=D) (t:=univ) (f:=letter p a) fun _ _ => mem_univ _
  change _=(D.card:ℤ)
  rw [sum,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  congr 2
  ext x
  simp only [mem_filter,D,at_child,and_assoc]

omit [NeZero N] in
theorem byColour_right [NeZero q] (eq : N=4*M) (A : Finset (ZMod N))
    (a b h k) (c : Fin 4) :
    ∑ i : Fin q, byColour eq A q a (b+1) h (child q b k i) c = byColour eq A q a b h k c := by
  have m := tally_kids (p:=q) b k A (fun x => atNode 3 a h x ∧ (colour eq x).val=c.val)
  simpa only [byColour,markedBox,boxAt,and_assoc,and_left_comm,and_comm] using m

omit [NeZero N] in
theorem byColour_left (eq : N=4*M) (A : Finset (ZMod N)) (q a b h k) (c : Fin 4) :
    ∑ i : Fin 3, byColour eq A q (a+1) b (child 3 a h i) k c = byColour eq A q a b h k c := by
  have m := tally_kids (p:=3) a h A (fun x => atNode q b k x ∧ (colour eq x).val=c.val)
  simpa only [byColour,markedBox,boxAt,and_assoc,and_left_comm,and_comm] using m

omit [NeZero N] in
theorem total_left (A : Finset (ZMod N)) (q a b h k) :
    ∑ i : Fin 3, totalAt A q (a+1) b (child 3 a h i) k = totalAt A q a b h k := by
  have m := tally_kids (p:=3) a h A (atNode q b k)
  simpa only [totalAt,boxAt,and_comm] using m

end OrderFour.Ternary
