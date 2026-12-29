import OrderFour.Uniqueness

/- After the selected binary position is fixed, cut the population
by that digit. The two remaining collections have the same size
by the target packing bound. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q]

def seq (x : ZMod (p^a)) : Atoms.Stream p :=
  fun i => ⟨x.val/p^i%p,Nat.mod_lt _ (NeZero.pos p)⟩

theorem seq_prefix (x y : ZMod (p^a)) (n : ℕ) (m : x.val ≡ y.val [MOD p^n]) :
    prefixOf (seq x) n = prefixOf (seq y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have low := ih (m.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ n)))
    rw [prefixOf,prefixOf,low]
    congr 1
    apply Fin.ext
    change x.val / p^n % p = y.val / p^n % p
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,← pow_succ,
      show x.val % p^(n+1) = y.val % p^(n+1) from m]

variable {X : Type*}

theorem clash_digit (c : X → ZMod (p^a)) (L : X → Finset (Fin a)) {x y : X}
    (h : Digits.Hit (L x ∩ L y) (c x) (c y)) :
    (finite (fun x => seq (c x)) L).clash 0 x y := by
  obtain ⟨⟨i,hi⟩,low,diff⟩ := h
  obtain ⟨hx,hy⟩ := mem_inter.mp hi
  refine ⟨i.val,mem_filter.mpr ⟨mem_image_of_mem Fin.val hx,Nat.zero_le _⟩,
    mem_filter.mpr ⟨mem_image_of_mem Fin.val hy,Nat.zero_le _⟩,seq_prefix _ _ _ low,?_⟩
  exact fun eq => diff (congrArg Fin.val eq)

def parityDigit (h : Primes p q) (t : Bool) (x : Cyclic p q a b) : Bool :=
  decide (Digits.letter (p:=2) (n:=2) (h.coords a b x).1.1 (if t then 1 else 0) = 1)

def AxisTests (h : Primes p q) (π : X → Cyclic p q a b) (t : Bool)
    (L : X → Finset (Fin a)) (R : X → Finset (Fin b)) :=
  ∀ x z, x ≠ z → separates (h.coords a b) (binary t) (L x ∩ L z) (R x ∩ R z) (π x) (π z)

variable {h : Primes p q} {π : X → Cyclic p q a b}
variable {t : Bool} {L : X → Finset (Fin a)} {R : X → Finset (Fin b)}

def planarP (π : X → Cyclic p q a b) (h : Primes p q) (L : X → Finset (Fin a)) :=
  finite (fun x => seq (h.coords a b (π x)).1.2) L

def planarQ (π : X → Cyclic p q a b) (h : Primes p q) (R : X → Finset (Fin b)) :=
  finite (fun x => seq (h.coords a b (π x)).2) R

theorem AxisTests.within (f : AxisTests h π t L R) {x z}
    (ne : x ≠ z) (agree : parityDigit h t (π x) = parityDigit h t (π z)) :
    (planarP π h L).clash 0 x z ∨ (planarQ π h R).clash 0 x z := by
  rcases f x z ne with b|l|r
  · obtain ⟨⟨i,hi⟩,_,diff⟩ := b
    obtain rfl := mem_singleton.mp hi
    unfold parityDigit at agree
    simp only [decide_eq_decide] at agree
    dsimp only at diff
    unfold Digits.letter at diff agree
    omega
  · exact Or.inl (clash_digit (fun x => (h.coords a b (π x)).1.2) L l)
  · exact Or.inr (clash_digit (fun x => (h.coords a b (π x)).2) R r)

variable [Fintype X]

def part (h : Primes p q) (π : X → Cyclic p q a b) (t j : Bool) : Finset X :=
  univ.filter (fun x => parityDigit h t (π x) = j)

theorem AxisTests.card (f : AxisTests h π t L R)
    (lp : ∀ x, (L x).card=u) (rq : ∀ x, (R x).card=v)
    (size : Fintype.card X=2*p^u*q^v) (j : Bool) :
    (part h π t j).card = p^u*q^v := by
  have le (i) : (part h π t i).card ≤ p^u*q^v := by
    apply packing (P:=planarP π h L) (Q:=planarQ π h R) (d:=0) (e:=0)
    · exact fun x _ => (finite_count _ L x).trans (lp x)
    · exact fun x _ => (finite_count _ R x).trans (rq x)
    · exact fun x hx z hz ne => f.within ne
        ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  have eq : (part h π t j).card + (part h π t (!j)).card = 2*(p^u*q^v) := by
    have s := card_filter_add_card_filter_not (s:=univ) (fun x => parityDigit h t (π x)=j)
    have co : (univ.filter (fun x => ¬parityDigit h t (π x)=j)) = part h π t (!j) := by
      ext x
      rw [mem_filter,part,mem_filter]
      cases j <;> cases parityDigit h t (π x) <;> simp
    rw [co,card_univ,size,mul_assoc] at s
    exact s
  have := le false
  have := le true
  cases j <;> simp only [Bool.not_false,Bool.not_true] at eq <;> omega

theorem AxisTests.valid (f : AxisTests h π t L R) (lp : ∀ x, (L x).card=u)
    (rq : ∀ x, (R x).card=v) (size : Fintype.card X=2*p^u*q^v) (j : Bool) :
    Valid (planarP (fun x : ↥(part h π t j) => π x.val) h (fun x => L x.val))
      (planarQ (fun x : ↥(part h π t j) => π x.val) h (fun x => R x.val)) univ 0 0 u v := by
  refine ⟨fun x _ => (finite_count _ _ x).trans (lp x.val),
    fun x _ => (finite_count _ _ x).trans (rq x.val),?_,?_⟩
  · rw [card_univ,Fintype.card_coe,f.card lp rq size]
  · intro x _ y _ ne
    exact f.within (x:=x.val) (z:=y.val) (fun he => ne (Subtype.ext he))
      ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)

theorem AxisTests.compare {L' : X → Finset (Fin a)} {R' : X → Finset (Fin b)}
    (f : AxisTests h π t L R) (g : AxisTests h π t L' R')
    (lp : ∀ x, (L x).card=u) (rq : ∀ x, (R x).card=v)
    (lp' : ∀ x, (L' x).card=u) (rq' : ∀ x, (R' x).card=v)
    (size : Fintype.card X=2*p^u*q^v) (x : X) : Compared p q u v (L x) (L' x) (R x) (R' x) := by
  have large : 4 < q := by
    have odd := Nat.odd_iff.mp (Nat.coprime_two_left.mp h.cq)
    have := h.lt
    have := h.odd
    omega
  let i := parityDigit h t (π x)
  have mem : x ∈ part h π t i := mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact Selections.compare h.left.two_le large h.pq (f.valid lp rq size i)
    (g.valid lp' rq' size i) ⟨x,mem⟩

end OrderFour.Selections
