import OrderFour.LocalTables

/- Recovering individual sign supports in Appendices B and C.
All counts are integers, including at a double corner. -/
set_option autoImplicit false
namespace OrderFour.Tables
variable {I J : Type*} {A L : I → J → ℤ}

private theorem bool_cases {D : Type*} {f : D → Bool} (v : Varies f) :
    ∃ i j, f i = true ∧ f j = false := by
  obtain ⟨i,j,hij⟩ := v
  cases hi : f i <;> cases hj : f j
  · exact (hij (hi.trans hj.symm)).elim
  · exact ⟨j,i,hj,hi⟩
  · exact ⟨i,j,hi,hj⟩
  · exact (hij (hi.trans hj.symm)).elim

theorem Diagonal.corners (h : Diagonal A) :
    ∃ i k j l, A i j = 1 ∧ A k l = -1 ∧ A i l = 0 ∧ A k j = 0 := by
  obtain ⟨r,s,hr,hs,shape⟩ := h
  obtain ⟨i,k,hi,hk⟩ := bool_cases hr
  obtain ⟨j,l,hj,hl⟩ := bool_cases hs
  exact ⟨i,k,j,l,by simp [shape,hi,hk,hj,hl]⟩

/-- For a colour of size r in a population of size n, multiply the
local counts by r. The two possible off-diagonal contributions are
zero and n, forcing n=2r. -/
theorem Diagonal.halves (h : Diagonal A) (add : Additive L) {n r : ℤ}
    (hr : 0 < r) (lt : r < n)
    (whole : ∀ i j, A i j ≠ 0 → L i j = r)
    (off : ∀ i j, A i j = 0 → L i j = 0 ∨ L i j = n) : n=2*r := by
  obtain ⟨i,k,j,l,hij,hkl,hil,hkj⟩ := h.corners
  have := add i k j l
  have := whole i j (by omega)
  have := whole k l (by omega)
  have := off i l hil
  have := off k j hkj
  omega

/-- Each position has its total multiplicity and its signed sum.
Additivity gives parallel complete lines in each sign separately. -/
theorem recover_signs (signed : Additive A) (count : Additive L)
    (p m : I → J → ℤ) (hp : ∀ i j, p i j = 0 ∨ p i j = 1)
    (hm : ∀ i j, m i j = 0 ∨ m i j = 1)
    (total : ∀ i j, L i j = p i j + m i j)
    (diff : ∀ i j, A i j = p i j - m i j) :
    Parallel p ∧ Parallel m := by
  have eq (i k : I) (j l : J) := count i k j l
  have se (i k : I) (j l : J) := signed i k j l
  simp only [total] at eq
  simp only [diff] at se
  constructor
  · apply Additive.binary _ hp
    intro i k j l
    have := eq i k j l
    have := se i k j l
    omega
  · apply Additive.binary _ hm
    intro i k j l
    have := eq i k j l
    have := se i k j l
    omega

theorem diagonal_restore (shape : Diagonal A) (signed : Additive A) (count : Additive L)
    {n r : ℤ} (hr : 0 < r) (lt : r < n)
    (whole : ∀ i j, A i j ≠ 0 → L i j = r)
    (off : ∀ i j, A i j = 0 → L i j = 0 ∨ L i j = n) :
    n=2*r ∧ ∃ p m : I → J → ℤ, Parallel p ∧ Parallel m ∧
      ∀ i j, (p i j = 0 ∨ p i j = 1) ∧ (m i j = 0 ∨ m i j = 1) ∧
        A i j = p i j - m i j ∧ L i j = r*(p i j + m i j) := by
  have hn := shape.halves count hr lt whole off
  obtain ⟨u,v,_,_,f⟩ := shape
  let W := fun i j => if A i j ≠ 0 then (1:ℤ) else if L i j=0 then 0 else 2
  have scale (i j) : L i j = r*W i j := by
    unfold W
    by_cases t : A i j = 0
    · have := off i j t
      simp only [t,ne_eq,not_true_eq_false,if_false,mul_ite,mul_zero]
      split <;> omega
    · rw [if_pos t,mul_one,whole i j t]
  have w : Additive W := by
    intro i k j l
    apply mul_left_cancel₀ hr.ne'
    rw [mul_add,mul_add,← scale,← scale,← scale,← scale,count i k j l]
  let p := fun i j => (W i j + A i j)/2
  let m := fun i j => (W i j - A i j)/2
  have v0 (i j) : (p i j = 0 ∨ p i j = 1) ∧ (m i j = 0 ∨ m i j = 1) ∧
      A i j = p i j - m i j ∧ W i j = p i j + m i j := by
    have hval : A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := by
      rw [f]
      split_ifs <;> omega
    unfold p m W
    split_ifs <;> omega
  obtain ⟨pp,pm⟩ := recover_signs signed w p m (fun i j => (v0 i j).1)
    (fun i j => (v0 i j).2.1) (fun i j => (v0 i j).2.2.2) (fun i j => (v0 i j).2.2.1)
  exact ⟨hn,p,m,pp,pm,fun i j => ⟨(v0 i j).1,(v0 i j).2.1,(v0 i j).2.2.1,
    (scale i j).trans (congrArg (r*·) (v0 i j).2.2.2)⟩⟩

/-- Additive count and three additive binary character sums imply
an additive indicator per colour by Walsh inversion. -/
theorem invert_four (a b c d : I → J → ℤ)
    (all : Additive (fun i j => a i j+b i j+c i j+d i j))
    (s : Additive (fun i j => a i j+b i j-c i j-d i j))
    (t : Additive (fun i j => a i j-b i j+c i j-d i j))
    (u : Additive (fun i j => a i j-b i j-c i j+d i j)) :
    Additive a ∧ Additive b ∧ Additive c ∧ Additive d := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro i k j l <;>
    have h0 := all i k j l <;> have h1 := s i k j l <;>
    have h2 := t i k j l <;> have h3 := u i k j l <;> dsimp only at * <;> omega

end OrderFour.Tables
