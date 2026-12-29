import OrderFour.Choice
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}

theorem Exact.size (h : Exact P Q s d e)
    (lc : ∀ x ∈ s, (P.tail d x).card=u) (rc : ∀ x ∈ s, (Q.tail e x).card=v) :
    s.card=p^u*q^v := by
  obtain ⟨x,hx,_⟩ := h (fun _ => 0) (fun _ => 0)
  have vl : v ≤ (Q.keys s e).card := (rc x hx.1) ▸ room Q s e x hx.1
  have same (t : Finset X) : node P t [] = t := filter_true_of_mem fun _ _ => rfl
  have ev := sum_counts P Q s e v rc []
  simp only [same] at ev
  have sz (b : Options (Q.keys s e)) :
      (keep Q s e (extend _ b)).card=p^u :=
    (h.fixRight _).size fun y hy => lc y (mem_filter.mp hy).1
  rw [sum_congr rfl (fun b _ => sz b),sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at ev
  apply Nat.mul_left_cancel (Nat.pow_pos (NeZero.pos q) (n:=(Q.keys s e).card-v))
  rw [← ev,mul_left_comm _ (p^u),← pow_add,Nat.sub_add_cancel vl,mul_comm]

omit [NeZero p] in
theorem Plan.clash_later {x y} (h : P.clash d x y) (same : P.seq x d=P.seq y d) :
    P.clash (d+1) x y := by
  obtain ⟨i,hx,hy,eq,ne⟩ := h
  obtain ⟨a,t⟩ := mem_filter.mp hx
  have lt : d < i := lt_of_le_of_ne t (fun e => ne (e ▸ same))
  exact ⟨i,mem_filter.mpr ⟨a,lt⟩,mem_filter.mpr ⟨(mem_filter.mp hy).1,lt⟩,eq,ne⟩

theorem Valid.branch (h : Valid P Q s d e u v) (sel : ∀ x ∈ s, d ∈ P.marks x)
    (i : Fin p) : Valid P Q (child P s d i) (d+1) e (u-1) v := by
  have ex : Exact P Q (child P s d i) (d+1) e := by
    intro a b
    obtain ⟨x,⟨hx,l,r⟩,uniq⟩ := h.exact (setAt a d i) b
    obtain ⟨left,right⟩ := (pass_set _ _).mp l
    refine ⟨x,⟨mem_filter.mpr ⟨hx,(left (sel x hx)).symm⟩,right,r⟩,?_⟩
    rintro y ⟨hy,py,qy⟩
    obtain ⟨hy,eq⟩ := mem_filter.mp hy
    exact uniq y ⟨hy,(pass_set _ _).mpr ⟨fun _ => eq.symm,py⟩,qy⟩
  have a (x) (hx : x ∈ child P s d i) : (P.tail (d+1) x).card=u-1 := by
    have m := (mem_filter.mp hx).1
    rw [tail_number,if_pos (sel x m),h.left x m]
  have b := fun x (hx : x ∈ child P s d i) => h.right x (mem_filter.mp hx).1
  refine ⟨a,b,ex.size a b,?_⟩
  intro x hx y hy ne
  obtain ⟨hx,fx⟩ := mem_filter.mp hx
  obtain ⟨hy,fy⟩ := mem_filter.mp hy
  exact (h.separated x hx y hy ne).imp_left fun t => Plan.clash_later t (fx.trans fy.symm)

omit [NeZero p] [NeZero q] in
theorem Valid.skip (h : Valid P Q s d e u v) {i : Fin p}
    (fix : ∀ x ∈ s, d ∉ P.marks x ∧ P.seq x d=i) :
    Valid P Q s (d+1) e u v := by
  refine ⟨?_,h.right,h.size,?_⟩
  · intro x hx
    rw [tail_number,if_neg (fix x hx).1,Nat.sub_zero,h.left x hx]
  · intro x hx y hy ne
    exact (h.separated x hx y hy ne).imp_left fun t =>
      Plan.clash_later t ((fix x hx).2.trans (fix y hy).2.symm)

theorem Valid.move (h : Valid P Q s d e u v) (go : Ready P s d)
    {x} (hx : x ∈ s) :
    Valid P Q (child P s d (P.seq x d)) (d+1) e
      (u - if d ∈ P.marks x then 1 else 0) v := by
  rcases go with sel|⟨i,fix⟩
  · rw [if_pos (sel _ hx)]
    exact h.branch sel _
  · rw [if_neg (fix x hx).1,Nat.sub_zero,(fix x hx).2,
      fixedChild (fun y hy => (fix y hy).2),if_pos rfl]
    exact h.skip fix

end OrderFour.Selections
