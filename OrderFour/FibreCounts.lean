import OrderFour.RestorePlan
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast
variable [NeZero p]

omit [NeZero p] in
theorem killed_multiple {x : ZMod N} (dv : p ∣ N) (hit : p • x=0) :
    ∃ k : ℕ, x=k • (↑(N/p):ZMod N) := by
  have ne : p≠0 := by intro e;rw [e,zero_dvd_iff] at dv;exact NeZero.ne N dv
  have h : N ∣ p*x.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul]
    exact hit
  have v : p*(N/p) ∣ p*x.val := by rwa [Nat.mul_div_cancel' dv]
  obtain ⟨k,hk⟩ := (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero ne)).mp v
  refine ⟨k,?_⟩
  rw [nsmul_eq_mul,mul_comm,← Nat.cast_mul,← hk,ZMod.natCast_zmod_val]

omit [NeZero N] in
theorem prime_equal (hp : p.Prime) (g : ZMod p → ℤ) (zero : coeff g 1=0)
    (x y : ZMod p) : g x=g y := by
  obtain ⟨a,b⟩ := canonical_step p hp (dvd_refl p)
  rw [Nat.div_self hp.pos,Nat.cast_one] at a b
  have h := (Contrast.compare g [1] (by
    intro t pt dv
    have e := ((Nat.dvd_prime hp).mp dv).resolve_left pt.ne_one
    subst t;exact ⟨_,by simp,b⟩) (by simpa using a)).mp zero
  have step (z : ZMod p) : g z=g (z+1) := sub_eq_zero.mp (congrFun h z)
  have add (n : ℕ) : g x=g (x+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc];exact ih.trans (step _)
  simpa [add_sub_cancel] using add (y-x).val

def EqualCounts {X : Type} (D : Finset X) (letter : X → Fin p) (w : X → ℤ) :=
  ∀ u v, (∑ x ∈ D with letter x=u, w x) = (∑ x ∈ D with letter x=v, w x)

omit [NeZero N] in
theorem count_transport {X : Type} (D : Finset X) (key : X → ZMod p)
    (letter : X → Fin p) (w : X → ℤ)
    (matchKey : ∀ x ∈ D, ∀ y ∈ D, key x=key y ↔ letter x=letter y)
    (eq : ∀ u v, (∑ x ∈ D with key x=u, w x) = (∑ x ∈ D with key x=v, w x)) :
    EqualCounts D letter w := by
  have existsKey (u) : ∃ v, D.filter (fun x => letter x=u)=D.filter (fun x => key x=v) := by
    by_cases occ : ∃ x ∈ D, letter x=u
    · obtain ⟨x,hx,rfl⟩ := occ
      exact ⟨key x,filter_congr (fun _ hy => (matchKey _ hy _ hx).symm)⟩
    push Not at occ
    have less : (D.image letter).card<p := by
      have inU : D.image letter ⊂ univ := by
        refine ⟨subset_univ _,fun v => ?_⟩
        obtain ⟨x,hx,he⟩ := mem_image.mp (v (mem_univ u))
        exact occ _ hx he
      simpa using card_lt_card inU
    have size : (D.image key).card≤(D.image letter).card := by
      have inv (i : ↥(D.image key)) := mem_image.mp i.property
      choose x hx hk using inv
      let put := fun i : ↥(D.image key) =>
        (⟨letter (x i),mem_image_of_mem letter (hx i)⟩ : ↥(D.image letter))
      have inj : Function.Injective put := by
        intro a b e
        have h : letter (x a)=letter (x b) := congrArg Subtype.val e
        exact Subtype.ext ((hk a).symm.trans
          (((matchKey _ (hx a) _ (hx b)).mpr h).trans (hk b)))
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective put inj
    obtain ⟨v,_,out⟩ := exists_mem_notMem_of_card_lt_card
      (show (D.image key).card<(univ : Finset (ZMod p)).card by
        rw [card_univ,ZMod.card];exact size.trans_lt less)
    refine ⟨v,filter_congr fun x hx => iff_of_false (occ x hx) (fun e => out ?_)⟩
    exact mem_image.mpr ⟨x,hx,e⟩
  intro u v
  obtain ⟨i,hi⟩ := existsKey u
  obtain ⟨j,hj⟩ := existsKey v
  rw [hi,hj]
  exact eq _ _

end OrderFour.Advance
