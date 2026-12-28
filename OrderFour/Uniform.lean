import OrderFour.Readout
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

/- The refinement and parity step of Proposition 7.3. The family of
stopping partitions is an input here. Matching of the two outputs is
specified with actual finite target sets and fibre multiplicities. -/
set_option autoImplicit false
namespace OrderFour.Uniform
open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

abbrev Cuts (X Y : Type*) := Y → X → Finset X

def zeros (bit : X → Bool) (s : Finset X) : Finset X :=
  s.filter (fun i => bit i = false)

def code (P : Cuts X Y) (x : X) : Y → Finset X := fun y => P y x

def part (P : Cuts X Y) (x : X) : Finset X :=
  univ.filter fun z => code P z = code P x

/-- A finite target set produces a pair of objects. Across the two
outputs each object in the stop occurs with the same multiplicity. -/
def Paired (bit : X → Bool) (s : Finset X) : Prop :=
  ∃ (n d : ℕ) (f g : Fin n → X), 0 < d ∧
    (∀ j, f j ∈ s ∧ g j ∈ s ∧ bit (f j) = bit (g j)) ∧
    ∀ x ∈ s, (univ.filter fun j => f j = x).card +
              (univ.filter fun j => g j = x).card = d ∧
             ((univ.filter fun j => f j = x).card = 0 ∨
              (univ.filter fun j => g j = x).card = 0)

omit [Fintype X] in
theorem paired_even {bit : X → Bool} {s : Finset X} (h : Paired bit s) :
    2 ∣ (zeros bit s).card := by
  obtain ⟨n,d,f,g,hd,agree,counts⟩ := h
  let a := (zeros bit s).filter (fun x => (univ.filter fun i => f i = x).card ≠ 0)
  let b := (zeros bit s).filter (fun x => (univ.filter fun i => f i = x).card = 0)
  have cover : a.card + b.card = (zeros bit s).card := by
    have t := card_filter_add_card_filter_not (s := zeros bit s)
       (fun x => (univ.filter fun i => f i = x).card = 0)
    rw [add_comm] at t
    exact t
  let t := univ.filter fun j => bit (f j) = false
  have mf : Set.MapsTo f (↑t) (↑a) := by
    intro j hj
    have hz := (mem_filter.mp hj).2
    have ne : 0 < (univ.filter fun i => f i = f j).card :=
      card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(agree j).1,hz⟩,ne.ne'⟩
  have mg : Set.MapsTo g (↑t) (↑b) := by
    intro j hj
    have hz := (mem_filter.mp hj).2
    have nz : 0 < (univ.filter fun i => g i = g j).card :=
      card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have eq := ((counts _ (agree j).2.1).2).resolve_right nz.ne'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(agree j).2.1,(agree j).2.2.symm.trans hz⟩,eq⟩
  have ca : t.card = a.card * d := by
    rw [card_eq_sum_card_fiberwise mf]
    calc
      _ = ∑ _x ∈ a, d := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨hx,hxf⟩ := mem_filter.mp hx
        obtain ⟨hx,hz⟩ := mem_filter.mp hx
        have eq : t.filter (fun i => f i = x) = univ.filter (fun i => f i = x) := by
          ext j
          simp only [t,mem_filter,mem_univ,true_and]
          exact and_iff_right_of_imp fun e => (congrArg bit e).trans hz
        rw [eq]
        have h1 := counts x hx
        exact (add_zero _).symm.trans
          ((congrArg (_ + ·) (h1.2.resolve_left hxf).symm).trans h1.1)
      _ = _ := by simp [nsmul_eq_mul]
  have cb : t.card = b.card * d := by
    rw [card_eq_sum_card_fiberwise mg]
    calc
      _ = ∑ _x ∈ b, d := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨hx,hxf⟩ := mem_filter.mp hx
        obtain ⟨hx,hz⟩ := mem_filter.mp hx
        have eq : t.filter (fun i => g i = x) = univ.filter (fun i => g i = x) := by
          ext j
          simp only [t,mem_filter,mem_univ,true_and]
          exact and_iff_right_of_imp fun e => (agree j).2.2.trans ((congrArg bit e).trans hz)
        rw [eq]
        have h1 := (counts x hx).1
        rwa [hxf,zero_add] at h1
      _ = _ := by simp [nsmul_eq_mul]
  have eq := Nat.mul_right_cancel hd (ca.symm.trans cb)
  exact ⟨a.card,by omega⟩


/-- Data from the stopping partitions for all columns. The high
case represents the two outcomes of the continuing procedure. -/
structure Stops (f : X → Y → Bool) (bit : X → Bool) (P : Cuts X Y) : Prop where
  own : ∀ x y, x ∈ P y x
  flat : ∀ x y z, z ∈ P y x → P y z = P y x
  even : ∀ x, 2 ∣ (part P x).card
  low : ∀ x y, f x y = false → (zeros bit (P y x)).card % 2 = 1
  high : ∀ x y, f x y = true →
    (∀ z ∈ P y x, bit z = bit x) ∨ (P y x = part P x ∧ Paired bit (P y x))

variable {f : X → Y → Bool} {bit : X → Bool} {P : Cuts X Y}

theorem Stops.sub (h : Stops f bit P) (x : X) (y : Y) : part P x ⊆ P y x := by
  intro z hz
  have e : P y z = P y x := congrFun (mem_filter.mp hz).2 y
  rw [← e]
  exact h.own z y

theorem Stops.highEven (h : Stops f bit P) {x : X} {y : Y} (hxy : f x y = true) :
    2 ∣ (zeros bit (part P x)).card := by
  rcases h.high x y hxy with he | ⟨he,hp⟩
  · cases hb : bit x with
    | false =>
      have t : zeros bit (part P x) = part P x := by
        ext z
        exact mem_filter.trans ⟨And.left,fun hz => ⟨hz,(he z (h.sub x y hz)).trans hb⟩⟩
      rw [t]
      exact h.even x
    | true =>
      have t : zeros bit (part P x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hz,h0⟩ := mem_filter.mp hz
        have h1 := (he z (h.sub x y hz)).trans hb
        simp [h0] at h1
      simp [t]
  · rw [← he]
    exact paired_even hp

theorem Stops.allLow (h : Stops f bit P) {x : X} {y : Y} (hxy : f x y = false) :
    ∃ z, ∀ j, f z j = false := by
  let W := zeros bit (P y x)
  let S := W.image (code P)
  have ht : Set.MapsTo (code P) (↑W) (↑S) := fun _ hz => mem_image_of_mem _ hz
  have odd : W.card % 2 = 1 := h.low x y hxy
  rw [card_eq_sum_card_fiberwise ht] at odd
  obtain ⟨c,hc,hodd⟩ := Readout.oddClass S
    (fun c => (W.filter fun z => code P z = c).card) odd
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  have hzx := h.flat x y z (mem_filter.mp hz).1
  have eq : (W.filter fun t => code P t = code P z) = zeros bit (part P z) := by
    ext u
    simp only [W,zeros,part,mem_filter,mem_univ,true_and]
    refine ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨?_,a.2⟩,a.1⟩⟩
    have e : P y u = P y z := congrFun a.1 y
    rw [← hzx,← e]
    exact h.own u y
  rw [eq] at hodd
  refine ⟨z,fun j => ?_⟩
  cases hj : f z j with
  | false => rfl
  | true =>
    have ev := h.highEven hj
    omega

/-- The row/column conflict closes the proof, provided stopping
data in both orientations. False is low in the forward reading. -/
theorem homogeneous [DecidableEq Y] {gb : Y → Bool} {Q : Cuts Y X}
    (h : Stops f bit P) (k : Stops (fun y x => !(f x y)) gb Q) :
    (∀ x y, f x y = false) ∨ (∀ x y, f x y = true) := by
  by_cases lo : ∃ x y, f x y = false
  · left
    obtain ⟨x,y,hxy⟩ := lo
    obtain ⟨z,hz⟩ := h.allLow hxy
    intro u v
    cases hu : f u v with
    | false => rfl
    | true =>
      obtain ⟨w,hw⟩ := k.allLow (x := v) (y := u) (by simp [hu])
      have hh := hw z
      simp [hz] at hh
  · right
    intro x y
    cases he : f x y with
    | true => rfl
    | false => exact False.elim (lo ⟨x,y,he⟩)

end OrderFour.Uniform
