import OrderFour.Invisible
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}


variable (t : Interior M A B D e P Q f π ρ j k)






variable {t}

variable [Fintype ι] {u : Fin p} {s : Fin q} (c : Corners t i u s)



open Changes

variable (g : ManyColours t i)

structure DoublePattern (g : ManyColours t i) : Prop where
  rows : Tables.Varies g.row
  cols : Tables.Varies g.col

def StateAt (t : Interior M A B D e P Q f π ρ j k) (i m : ι) (u : Fin p) (s : Fin q) :=
  sameGroup t.dep j k D m ∧ P m=D ∧ t.key m=location t i u s

def Opposite (g : ManyColours t i) : Prop :=
  ∀ u v s w m n, StateAt t i m u s → StateAt t i n v w → g.row u≠g.row v →
  ∀ x z, Joint t x z → colour t.eq x≠colour t.eq z →
    contrast M e x z (f m)= -contrast M e x z (f n)

variable {g} (blocks : DoublePattern g) (opposite : Opposite g) {l n : ι}

omit [Fintype ι] in
theorem StateAt.cell (g : ManyColours t i) (atS : StateAt t i m u s) :
    g.row u=g.col s :=
  (g.present u s).mp ⟨m,atS⟩

include blocks opposite in
omit [Fintype ι] in
theorem Opposite.same {v : Fin p} {w : Fin q}
    (one : StateAt t i m u s) (two : StateAt t i n v w) (same : g.row u=g.row v)
    (pair : Joint t x z) :
    contrast M e x z (f m)=contrast M e x z (f n) := by
  by_cases c : colour t.eq x=colour t.eq z
  · rw [contrast,contrast,same_sign t.eq _ c,same_sign t.eq _ c,sign_square,sign_square]
  obtain ⟨a,ea⟩ := onto_bool blocks.rows (!(g.row u))
  obtain ⟨b,eb⟩ := onto_bool blocks.cols (!(g.row u))
  obtain ⟨l,g1,f1,h1⟩ := g.point a b (ea.trans eb.symm)
  have t0 : StateAt t i l a b := ⟨g1,f1,h1⟩
  have ne : g.row u≠g.row a := by rw [ea];simp
  exact (opposite _ _ _ _ _ _ one t0 ne _ _ pair c).trans
    (opposite _ _ _ _ _ _ two t0 (same ▸ ne) _ _ pair c).symm

omit [Fintype ι] [NeZero N] [NeZero p] [NeZero q] in
theorem repeat_four (pq : 4<q) (f : Fin q → Bool × Bool) :
    ∃ u v, u≠v ∧ f u=f v := by
  by_contra! no
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact no _ _ ne eq
  have e := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at e
  omega

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem same_label_score (eq : N=4*M) (e : Bool) (same : colour eq y=colour eq w) (x : ZMod N) :
    score e M y w x=1 := by
  have sw (a b : ZMod N) : colourSign M e a b=colourSign M e b a := by
    have h : vertical M e a b=vertical M e b a := by
      unfold vertical shearPhase
      rw [mul_comm a,mul_comm (lowBit a)]
    unfold colourSign
    split_ifs <;> first | rfl | grind
  rw [score,sw x y,sw x w,same_sign eq e same,sign_square]

include blocks opposite in
omit [Fintype ι] in
theorem Opposite.uniform_q (pr : Primes p q) (pair : Joint t x z)
    (ne : colour t.eq x≠colour t.eq z) :
    Balanced D (fun x => digitsOf ρ x k.rev.val) := by
  have more : ∃ y ∈ D, colour t.eq y≠colour t.eq x ∧ colour t.eq y≠colour t.eq z := by
    by_contra! no
    apply g.many.not_ge
    exact small_palette _ _ _ (fun a ha => or_iff_not_imp_left.mpr (no a ha))
  obtain ⟨y,_,yx,yz⟩ := more
  choose w hit using fun b => onto_bool blocks.rows b
  choose idx occ using fun u => (show ∃ m, StateAt t i m (w (g.col u)) u from
    (g.present (w (g.col u)) u).mpr (hit _))
  have atS (u) : StateAt t i (idx u) (w (g.col u)) u := occ u
  let h (u) := contrast M e x y (f (idx u))
  obtain ⟨a,b,d,e⟩ := repeat_four (Primes_bounds pr).2.1
    (fun u => (g.col u, decide (h u=1)))
  obtain ⟨eq,sg⟩ := Prod.mk.inj e
  have value : h a=h b := by
    have h1 : h a=1 ∨ h a= -1 := pair_values _ _ _ _ _
    have h2 : h b=1 ∨ h b= -1 := pair_values _ _ _ _ _
    have k := decide_eq_decide.mp sg
    omega
  have first := atS a
  have second := atS b
  have matchRow : g.row (w (g.col a))=g.row (w (g.col b)) := by rw [eq]
  have s := opposite.same blocks first second matchRow pair
  have same := three_labels t.eq t.odd ne yx.symm yz.symm s value
  have q0 := first.2.2
  rw [eq] at q0
  have adj := t.near_q (Subset.refl D) (y:=f (idx a)) (w:=f (idx b)) q0 second.2.2 d
  have comp := relative_counts_q t (show x ∈ P (idx a) by rw [first.2.1];exact pair.hx)
    (show x ∈ P (idx b) by rw [second.2.1];exact pair.hx) second.2.1 adj
  exact equal_plain comp one_ne_zero (fun i _ => same_label_score t.eq _ same i)

end OrderFour.Advance
