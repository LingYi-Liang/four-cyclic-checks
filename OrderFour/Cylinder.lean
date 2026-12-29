import OrderFour.StreamCounts
import Mathlib.Data.Fintype.Pi

/- Finite target assignments. The index set is precisely a finite
collection of parent words. Every object has a cylinder of targets
on which it passes. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q : ℕ} [NeZero p] [NeZero q]
variable {X : Type*}

structure Plan (X : Type*) (p : ℕ) where
  seq : X → Atoms.Stream p
  marks : X → Finset ℕ

def Plan.tail (P : Plan X p) (d : ℕ) (x : X) :=
  (P.marks x).filter (fun i => d ≤ i)

def Plan.parents (P : Plan X p) (d : ℕ) (x : X) :=
  (P.tail d x).image (prefixOf (P.seq x))

def Plan.pass (P : Plan X p) (d : ℕ) (x : X) (t : Word p → Fin p) :=
  ∀ i ∈ P.tail d x, t (prefixOf (P.seq x) i) = P.seq x i

def Plan.clash (P : Plan X p) (d : ℕ) (x y : X) :=
  ∃ i ∈ P.tail d x, i ∈ P.tail d y ∧ prefixOf (P.seq x) i = prefixOf (P.seq y) i ∧
    P.seq x i ≠ P.seq y i

variable {P : Plan X p} {Q : Plan X q} {d e : ℕ}

omit [NeZero p] in
theorem conflict {x y} (h : P.clash d x y) {t}
    (hx : P.pass d x t) (hy : P.pass d y t) : False := by
  obtain ⟨i,a,b,c,ne⟩ := h
  exact ne ((hx i a).symm.trans ((congrArg t c).trans (hy i b)))

omit [NeZero p] in
theorem parents_card (P : Plan X p) (d : ℕ) (x : X) :
    (P.parents d x).card = (P.tail d x).card := by
  apply card_image_of_injective
  intro i j h
  simpa only [prefix_length] using congrArg List.length h

def Plan.keys (P : Plan X p) (s : Finset X) (d : ℕ) :=
  s.biUnion (P.parents d)

omit [NeZero p] in
theorem Plan.subkeys (P : Plan X p) (s : Finset X) (d : ℕ) {x} (hx : x ∈ s) :
    P.parents d x ⊆ P.keys s d :=
  fun _ hw => mem_biUnion.mpr ⟨x,hx,hw⟩

abbrev Options (U : Finset (Word p)) := ↥U → Fin p

def extend (U : Finset (Word p)) (t : Options U) (w : Word p) :=
  if h : w ∈ U then t ⟨w,h⟩ else 0

def event (P : Plan X p) (U : Finset (Word p)) (d : ℕ) (x : X) : Finset (Options U) :=
  univ.filter (fun t => P.pass d x (extend U t))

theorem event_full (P : Plan X p) (U : Finset (Word p)) (d : ℕ) (x : X)
    (sub : P.parents d x ⊆ U) (t : Word p → Fin p) :
    (fun w : ↥U => t w.val) ∈ event P U d x ↔ P.pass d x t := by
  rw [event,mem_filter,and_iff_right (mem_univ _)]
  unfold Plan.pass
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [extend,dif_pos (sub (mem_image_of_mem _ hi))]

theorem event_count (P : Plan X p) (U : Finset (Word p)) (d : ℕ) (x : X)
    (sub : P.parents d x ⊆ U) :
    (event P U d x).card = p^(U.card - (P.tail d x).card) := by
  let L := P.parents d x
  let s := fun w : ↥U => if w.val ∈ L then ({P.seq x w.val.length} : Finset (Fin p))
    else univ
  have eq : event P U d x = Fintype.piFinset s := by
    ext t
    rw [event,mem_filter,Fintype.mem_piFinset,and_iff_right (mem_univ t)]
    constructor
    · intro h w
      unfold s
      split
      next hw =>
        obtain ⟨i,hi,he⟩ := mem_image.mp hw
        have g := h i hi
        have hw' := sub (mem_image_of_mem (prefixOf (P.seq x)) hi)
        rw [extend,dif_pos hw'] at g
        have we : (⟨_,hw'⟩:↥U)=w := Subtype.ext he
        rw [we] at g
        rw [mem_singleton,← he,prefix_length,g]
      next => exact mem_univ _
    · intro h i hi
      have hw : prefixOf (P.seq x) i ∈ L := mem_image_of_mem _ hi
      have e := h ⟨_,sub hw⟩
      simpa only [s,if_pos hw,mem_singleton,prefix_length,extend,dif_pos (sub hw)] using e
  have num : (univ.filter (fun w : ↥U => w.val ∈ L)).card = L.card := by
    refine card_bij (fun w _ => w.val) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Subtype.ext h) ?_
    exact fun w hw => ⟨⟨w,sub hw⟩,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
  have total := card_filter_add_card_filter_not (s:=univ) (fun w : ↥U => w.val ∈ L)
  rw [num,card_univ,Fintype.card_coe,show L.card = _ from parents_card P d x] at total
  rw [eq,Fintype.card_piFinset]
  have he (w : ↥U) : (s w).card = if w.val ∈ L then 1 else p := by
    unfold s;split <;> simp
  simp_rw [he]
  rw [prod_ite,prod_const_one,one_mul,prod_const]
  congr 1
  omega

end OrderFour.Selections
