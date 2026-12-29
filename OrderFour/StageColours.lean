import OrderFour.RealizeStrip
import OrderFour.EvenParent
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

def Admissible (eq : N=4*M) (S : Finset (Place N)) :=
  ∀ i ∈ S, 2<(palette eq i.row.pts).card → 2 ∣ i.row.pts.card

omit [NeZero N] [NeZero p] [NeZero q] in
theorem admissible_swap {eq : N=4*M} :
    Admissible eq (exchange U) ↔ Admissible eq U := by
  constructor
  · exact fun h i hi => h i.swap (mem_map.mpr ⟨_,hi,rfl⟩)
  rintro h i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact h j hj

include env

omit [NeZero q] in
theorem StripMove.colours (st : StripMove q b M A B D W R T e π j s v)
    (old : Admissible env.eq (family (colStrip D W R T π j s v))) :
    Admissible env.eq (family (rowStrip D W R T π j s v)) := by
  intro m hm big
  obtain ⟨i,rfl⟩ := mem_family.mp hm
  have cap : (palette env.eq (part π R j.rev i)).card ≤ (palette env.eq R).card :=
    card_le_card (image_mono _ (filter_subset _ _))
  have div : 2 ∣ R.card := old _ (in_family _ 0) (lt_of_lt_of_le big cap)
  rw [← st.band.equal env.eq env.sz env.odd env.cop env.sp i] at div
  exact (Nat.coprime_two_left.mpr env.op).dvd_of_dvd_mul_left div

theorem Action.colours (act : Action M A B e π ρ R T U V) :
    Admissible env.eq U → Admissible env.eq V := by
  intro h
  cases act with
  | skipL k =>
    intro i hi
    rw [mem_singleton.mp hi,← k.rows]
    exact h _ (mem_singleton_self _)
  | @skipR x y k =>
    intro i hi
    rw [mem_singleton.mp hi]
    simp only [Place.swap,Wing.swap,← k.rows]
    exact h x.swap (mem_singleton_self _)
  | left l => exact l.colours env h
  | right l => exact admissible_swap.mpr (l.colours env.swap (admissible_swap.mp h))
  | cut g =>
    intro i hi big
    obtain ⟨k,rfl⟩ := mem_family.mp hi
    exact (big.not_ge (split_law env.sp env.eq env.odd g.step k)).elim
  | restore g =>
    intro i hi _
    obtain ⟨k,rfl⟩ := mem_family.mp hi
    exact ⟨_,g.step.equal_card false⟩

theorem Journey.colours (path : Journey M A B e π ρ S Z) (start : Admissible env.eq S) :
    Admissible env.eq Z := by
  induction path with
  | start => exact start
  | more _ act sub ih =>
    intro i hi
    exact (mem_union.mp hi).elim (fun h => act.colours env (fun _ hk => ih _ (sub hk)) _ h)
      (fun h => ih _ (mem_sdiff.mp h).1)

end OrderFour.Process
