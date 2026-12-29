import OrderFour.Neighbours
import OrderFour.Physical
import OrderFour.Transport

/- The local direction calculation, without the global projections
of Section 5. We keep the multiplier |R|*|T| instead of dividing. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Direct
open Finset Rect Filtering
open scoped Classical
variable {N M : ℕ} [NeZero N]
variable {A B D R W T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ} {e : Bool}

def oddCols (B : Finset (ZMod N)) := B.filter fun w => bit w = true

def act (F : ZMod N → ZMod N → ℂ) (S R : Finset (ZMod N)) (x y : ZMod N) : ℂ :=
  ∑ w ∈ S, F x w * corr F R y w

omit [NeZero N] in
theorem transpose_act (F : ZMod N → ZMod N → ℂ) (T R : Finset (ZMod N)) (x y : ZMod N) :
    act F T R x y = ∑ z ∈ R, F z y * ∑ w ∈ T, F x w * star (F z w) := by
  simp only [act,corr,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  ring

omit [NeZero N] in
theorem localize (f : Pairing A B F) (hr : Saturated A B F R W)
    {y} (hy : y ∈ W) (x : ZMod N) :
    act F (oddCols B) R x y = act F (oddCols W) R x y := by
  symm
  apply sum_subset
  · intro w hw
    exact mem_filter.mpr ⟨hr.cols (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  intro w hw no
  have out : w ∉ W := fun h => no (mem_filter.mpr ⟨h,(mem_filter.mp hw).2⟩)
  have z := hr.outside f.row hy (mem_filter.mp hw).1 out
  have inv : corr F R y w = star (corr F R w y) := by
    unfold corr; rw [star_sum]; exact sum_congr rfl fun _ _ => by rw [star_mul,star_star]
  rw [inv,z,star_zero,mul_zero]

omit [NeZero N] in
theorem act_formula (f : Pairing A B F) (hr : Saturated A B F R W)
    (ht : Saturated A B F D T) (sub : R ⊆ D) (col : T=oddCols W)
    {x y z u} (hx : x ∈ A) (hy : y ∈ W) (hz : z ∈ R) (hu : u ∈ T) :
    act F (oddCols B) R x y =
      if x ∈ D then ((R.card*T.card:ℕ):ℂ) * F x u * (F z y * star (F z u)) else 0 := by
  have uw : u ∈ W := (mem_filter.mp (col ▸ hu : u ∈ oddCols W)).1
  rw [localize f hr hy,← col,transpose_act]
  have row (i) (hi : i ∈ R) :
      (∑ w ∈ T, F x w * star (F i w)) =
        if x ∈ D then (T.card:ℂ)*(F x u * star (F i u)) else 0 := by
    by_cases inD : x ∈ D
    · rw [if_pos inD,← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun _ hw => proportional f.col ht.rank.reverse hw hu inD (sub hi)
    · rw [if_neg inD]
      exact (ht.reverse f).outside f.col (sub hi) hx inD
  split
  next inside =>
    rw [Nat.cast_mul,show ∀ r t a b : ℂ, r*t*a*b = r*(t*a*b) by intros;ring,
        ← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rw [row i hi,if_pos inside,← proportional f.row hr.rank hi hz hy uw]
    ring
  next outside =>
    exact sum_eq_zero fun i hi => by rw [row i hi,if_neg outside,mul_zero]

omit [NeZero N] in
theorem act_value (f : Pairing A B F) (hr : Saturated A B F R W)
    (ht : Saturated A B F D T) (sub : R ⊆ D) (col : T=oddCols W)
    (sign : ∀ y ∈ W, ∀ u ∈ W, UpToSign F D y u)
    {x y} (hx : x ∈ A) (hy : y ∈ W) :
    ∃ ε : ℂ, (ε=1 ∨ ε= -1) ∧ act F (oddCols B) R x y =
      if x ∈ D then ε * ((R.card*T.card:ℕ):ℂ) * F x y else 0 := by
  obtain ⟨z,hz⟩ := hr.nr
  obtain ⟨u,hu⟩ := ht.nt
  rw [act_formula f hr ht sub col hx hy hz hu]
  by_cases h : x ∈ D
  · obtain ⟨d,_,s⟩ := sign y hy u (mem_filter.mp (col ▸ hu : u ∈ oddCols W)).1
    obtain ⟨eps,pm,he⟩ : ∃ ε : ℂ, (ε=1 ∨ ε= -1) ∧
        F z y * star (F z u) = ε * (F x y * star (F x u)) := by
      rcases s z (sub hz) with ez|ez <;> rcases s x h with ex|ex
      · exact ⟨1,Or.inl rfl,by rw [ex,ez,one_mul]⟩
      · exact ⟨-1,Or.inr rfl,by rw [ex,ez];ring⟩
      · exact ⟨-1,Or.inr rfl,by rw [ex,ez];ring⟩
      · exact ⟨1,Or.inl rfl,by rw [ex,ez,one_mul]⟩
    refine ⟨eps,pm,?_⟩
    rw [if_pos h,if_pos h,he]
    calc
      _ = eps*((R.card*T.card:ℕ):ℂ) * F x y * (F x u * star (F x u)) := by ring
      _ = _ := by rw [f.row.unit,mul_one]
  · exact ⟨1,Or.inl rfl,by rw [if_neg h,if_neg h]⟩

end OrderFour.Direct
