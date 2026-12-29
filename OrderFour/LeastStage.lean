import OrderFour.WorkMeasure
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {S U V Z : Finset (Place N)}
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {i : Fin p}
variable {ρ : ZMod N →+* ZMod (q^b)} {k : Fin b}
variable {f g : ZMod N → Bool}
variable (env : Setting p q a b M A B)

omit [NeZero p] [NeZero q] [NeZero N] in
theorem least_value {X : Type} (P : X → Prop) (f : X → ℕ) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  obtain ⟨a,ha⟩ := h
  have ne : ∃ n, ∃ x, P x ∧ f x=n := ⟨_,a,ha,rfl⟩
  obtain ⟨x,hx,k⟩ := Nat.find_spec ne
  exact ⟨x,hx,fun y hy => k.le.trans (Nat.find_min' ne ⟨y,hy,rfl⟩)⟩

/-- First minimize the unread odd depths, then minimize the number
of even row supports at that depth. A restoration may increase the
second quantity temporarily. -/
structure Lowest (M : ℕ) (A B : Finset (ZMod N)) (e : Bool)
    (π : ZMod N →+* ZMod (p^a)) (ρ : ZMod N →+* ZMod (q^b)) (S : Finset (Place N)) : Prop where
  stage : Stage p q a b A B e S
  first : ∀ U, Journey M A B e π ρ S U → work S ≤ work U

structure Least (M : ℕ) (A B : Finset (ZMod N)) (e : Bool)
    (π : ZMod N →+* ZMod (p^a)) (ρ : ZMod N →+* ZMod (q^b)) (S : Finset (Place N))
    : Prop extends Lowest M A B e π ρ S where
  second : ∀ U, Journey M A B e π ρ S U → work S=work U → doubles S ≤ doubles U

variable (m : Lowest M A B e π ρ S) (l : Least M A B e π ρ S)

include env in
theorem reachable_least (valid : Stage p q a b A B e S)
    (π : ZMod N →+* ZMod (p^a)) (ρ : ZMod N →+* ZMod (q^b)) :
    ∃ U, Journey M A B e π ρ S U ∧ Least M A B e π ρ U := by
  let J := Journey M A B e π ρ S
  obtain ⟨W,r,lo⟩ := least_value J work ⟨S,.start⟩
  obtain ⟨V,d,small⟩ := least_value (fun V => J V ∧ work W=work V) doubles ⟨W,r,rfl⟩
  have visit : Journey M A B e π ρ S V := d.1
  exact ⟨V,visit,⟨⟨visit.valid env valid,fun U h =>
    d.2.ge.trans (lo _ (visit.trans h))⟩,fun U h e => small _ ⟨visit.trans h,d.2.trans e⟩⟩⟩

include m in
theorem Lowest.swap : Lowest M A B e ρ π (exchange S) := by
  refine ⟨m.stage.exchange,?_⟩
  intro U h
  have t := h.swap
  rw [exchange_twice] at t
  simpa only [work_swap] using m.first _ t

include l in
theorem Least.swap : Least M A B e ρ π (exchange S) := by
  refine ⟨l.toLowest.swap,?_⟩
  intro U h eq
  have t := h.swap
  rw [exchange_twice] at t
  rw [work_swap] at eq
  simpa only [double_swap] using l.second _ t (by rw [work_swap,eq])

variable (st : Action M A B e π ρ R T U V)
include env m st

theorem Lowest.bound (sub : U ⊆ S) : work U ≤ work V := by
  have := (st.balance env m.stage sub).1
  have := m.first _ (.more .start st sub)
  omega

theorem Lowest.keep (sub : U ⊆ S) (same : work U=work V) :
    Lowest M A B e π ρ (V ∪ (S \ U)) := by
  refine ⟨(st.apply_to env m.stage sub).1,?_⟩
  intro T h
  have := (st.balance env m.stage sub).1
  have := m.first _ ((Journey.more Journey.start st sub).trans h)
  omega

omit st

theorem Lowest.no_skip {x y : Place N} (h : Bypass p q a b A B e x y) (hx : x ∈ S) :
    False :=
  h.less.not_ge (m.bound env (.skipL h) (singleton_subset_iff.mpr hx))

theorem Lowest.changes {x : Place N} (hx : x ∈ S) (lt : x.row.l<a) :
    ∃ w ∈ x.row.pts, ∃ z ∈ x.row.pts, digitsOf π w x.row.l≠digitsOf π z x.row.l := by
  by_contra! fixed
  have good := m.stage.legal _ hx
  obtain ⟨z,hz⟩ := good.sat.nr
  obtain ⟨_,b⟩ := good.skip env lt (fun _ h => fixed _ h _ hz)
  exact m.no_skip env b hx

theorem Lowest.no_line (h : StripMove q b M A B D W R T e π j s v)
    (inc : family (colStrip D W R T π j s v) ⊆ S) : False :=
  (h.less env).not_ge (m.bound env (.left h) inc)

omit m
include l in
theorem Least.no_cut (h : Gate p q a b M A B D W e f g r s u v)
    (inc : family (colGate D W g r s u v) ⊆ S) : False := by
  have step := Action.cut (π:=π) (ρ:=ρ) h
  obtain ⟨a,b⟩ := step.balance env l.stage inc
  have := l.second _ (.more .start step inc) (by have := h.level;omega)
  have := h.fewer env
  omega

end OrderFour.Process
