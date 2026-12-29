import OrderFour.Condition
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}

omit [NeZero p] [NeZero q] in
theorem Valid.swap (h : Valid P Q s d e u v) : Valid Q P s e d v u := by
  exact ⟨h.right,h.left,h.size.trans (mul_comm _ _),
    fun x hx y hy ne => (h.separated _ hx _ hy ne).symm⟩

def keep (Q : Plan X q) (s : Finset X) (e : ℕ) (b : Word q → Fin q) : Finset X :=
  s.filter fun x => Q.pass e x b

theorem Valid.conditional (h : Valid P Q s d e u v) (b : Word q → Fin q) :
    GoodOne P (keep Q s e b) d ∧ (keep Q s e b).card = p^u := by
  have he := h.exact.fixRight b
  have cnt := fun x (hx : x ∈ keep Q s e b) => h.left x (mem_filter.mp hx).1
  exact ⟨⟨he,u,cnt⟩,he.size cnt⟩

omit [NeZero p] in
theorem sum_counts (P : Plan X p) (Q : Plan X q) (s : Finset X) (e v : ℕ)
    (num : ∀ x ∈ s, (Q.tail e x).card=v) (w : Word p) :
    (∑ b : Options (Q.keys s e), (node P (keep Q s e (extend _ b)) w).card) =
      q^((Q.keys s e).card-v)*(node P s w).card := by
  let U := Q.keys s e
  let r := node P s w
  have eq (b : Options U) : node P (keep Q s e (extend _ b)) w =
      r.filter (fun x => b ∈ event Q U e x) := by
    ext x
    rw [node,keep,mem_filter,mem_filter,mem_filter,event,mem_filter]
    simp only [r,node,mem_filter,mem_univ,true_and]
    exact ⟨fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩,fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩⟩
  change (∑ b : Options U, (node P (keep Q s e (extend U b)) w).card) = q^(U.card-v)*r.card
  simp_rw [eq,card_filter]
  rw [sum_comm]
  have ct (x) (hx : x ∈ r) :
      (∑ b : Options U, if b ∈ event Q U e x then 1 else (0:ℕ)) = q^(U.card-v) := by
    have hs : x ∈ s := (mem_filter.mp hx).1
    rw [← card_filter,filter_mem_eq_inter,univ_inter,← num x hs]
    exact event_count Q _ _ _ (Q.subkeys _ _ hs)
  rw [sum_congr rfl ct,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

/-- Obtain the conditional counts required by the crossing proof
from valid selections, including the coprime number of copies. -/
def Valid.samples {a : Trace p} (hp : 2 ≤ p) (cp : Nat.Coprime p q)
    (h : Valid P Q s a.length e (u-weight a) v)
    (base : ∀ x ∈ s, Fits (digits a) (P.seq x)) :
    Samples p a u (fun w => (node P s w).card) := by
  let U := Q.keys s e
  let f := fun b : Options U => keep Q s e (extend U b)
  have sub (b : Options U) : f b ⊆ s := filter_subset _ _
  have same (b : Options U) (x) (hx : x ∈ f b) :
      digits a = prefixOf (P.seq x) a.length := by
    have he := base x (sub b hx)
    simpa only [Fits,digits_length] using he
  let tree := fun b : Options U =>
    conditioned hp (h.conditional (extend U b)).1
      (fun x hx y hy => (same b x hx).symm.trans (same b y hy))
  let eq := (Fintype.equivFin (Options U)).symm
  refine ⟨Fintype.card (Options U),fun i => tree (eq i),q^(U.card-v),cp.pow_right _,?_,?_⟩
  · intro i
    have g : node P (f (eq i)) (digits a) = f (eq i) :=
      filter_true_of_mem fun x hx => base x (sub (eq i) hx)
    change (node P (f (eq i)) (digits a)).card = _
    rw [g]
    exact (h.conditional _).2
  · intro w _
    exact (Equiv.sum_comp eq (fun b => (node P (f b) w).card)).trans
      (sum_counts P Q s e v h.right w)

end OrderFour.Selections
