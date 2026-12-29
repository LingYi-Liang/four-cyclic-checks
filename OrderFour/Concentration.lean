import OrderFour.Pooled
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

variable [NeZero q] {a : Counts} {f : Groups q} {b : Fin q → Counts}
variable (step : Release a b f) (inv : Invariant a) (current : Live a (f 0))

structure Focus (a : Counts) (b : Fin q → Counts) (i : Fin q) : Prop where
  d : (b i).h1=a.h1
  d' : (b i).h2=a.h2
  l : (b i).l1=a.l1
  l' : (b i).l3=a.l3
  rest : ∀ j, j≠i → (b j).h1=0 ∧ (b j).h2=0 ∧ (b j).l1=0 ∧ (b j).l3=0

variable {i : Fin q} (point : Focus a b i)

include step in
theorem Release.part {j} : (b j).l2≤a.l2 := by
  rw [← step.l2]
  exact single_le_sum (f:=fun t => (b t).l2) (fun k _ => (step.nn k).2.2.2.2.1)
    (mem_univ j)

include inv point
omit [NeZero q] in
theorem Focus.keep (eq : a.l2%2=(b i).l2%2) : Invariant (b i) := by
  obtain ⟨pos,d,e,p,g,h⟩ := inv
  constructor <;> simp only [point.d,point.d',point.l,point.l'] <;> omega

include step
theorem Focus.odd_column {z w c} (hit : newColumn f z w c) :
    ¬evenColour c ∧ ∀ j, j≠i →
      2*(b j).l2 = 2*(b i).l2+3*a.h1+2*sign c*a.l1 := by
  obtain ⟨k,hk⟩ := other_digit step.big i
  have d (j) (hj : j≠i) : (delta (b i) (b j)).h1=a.h1 := by
    simp only [delta,point.d,(point.rest j hj).1,sub_zero]
  have l (j) (hj : j≠i) : (delta (b i) (b j)).l1=a.l1 := by
    simp only [delta,point.l,(point.rest j hj).2.2.1,sub_zero]
  have odd := inv.no_even (step.column _ _ _ hit i k) (d k hk) (l k hk)
  refine ⟨odd,fun j hj => ?_⟩
  have h := ((step.column _ _ _ hit i j).odd odd).2.2
  rw [d j hj,l j hj] at h
  simp only [delta] at h
  omega

theorem Focus.unique_colour {z w c} (hit : newColumn f z w c) :
    singleOdd f c := by
  have m := point.odd_column step inv hit
  refine ⟨m.1,fun z' w' c' hit' => ?_⟩
  have n := point.odd_column step inv hit'
  have a1 := m.1
  have a2 := n.1
  unfold evenColour at a1 a2
  obtain ⟨k,hk⟩ := other_digit step.big i
  have e := (m.2 k hk).symm.trans (n.2 k hk)
  have := inv.odd_part
  apply Fin.ext
  rcases show c.val=1 ∨ c.val=3 by omega with p|p <;>
    rcases show c'.val=1 ∨ c'.val=3 by omega with s|s <;>
      norm_num [sign,p,s] at e <;> omega

theorem Focus.off_counts {z w c} (hit : newColumn f z w c) :
    a.l2%2=(b i).l2%2 ∧ TwoSep b ∧ a.l2>0 := by
  obtain ⟨k,hk⟩ := other_digit step.big i
  have v := point.odd_column step inv hit
  have m := v.2 k hk
  have par : a.l2%2=(b i).l2%2 := by
    rw [← step.l2]
    exact parity_sum step.odd (fun x => (b x).l2) i (b k).l2 (fun z ne => by
      have eq := v.2 z ne
      omega)
  have pos : 0<(b k).l2 := by
    have nn := (step.nn k).2.2.2.2.1
    have := inv.parity
    have := inv.mod4
    unfold sign at m
    split at m <;> omega
  exact ⟨par,⟨i,k,hk.symm,Or.inl (by rw [point.d];exact inv.positive),pos⟩,
    pos.trans_le step.part⟩

end OrderFour.Ternary
