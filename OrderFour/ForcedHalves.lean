import OrderFour.Trials
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling Filtering
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {A B : Finset (Cyclic p q a b)}
variable {P : Plan (↥A) p} {Q : Plan (↥A) q}

variable {y : ↥B} {t : ↥A → Bool}

def halves (t : ↥A → Bool) (x : ↥A) : Bool := groupBit x.val (t x)

theorem Trials.half_exact (h : Primes p q) (sp : Spectral A B)
    (tr : Trials B y P Q t) (i : Bool) : Exact P Q (side univ (halves t) i) 0 0 := by
  intro l r
  have separate {x z} (ne : x ≠ z) (px : P.pass 0 x l) (qx : Q.pass 0 x r)
      (pz : P.pass 0 z l) (qz : Q.pass 0 z r) : halves t x ≠ halves t z :=
    (tr.different h sp ne ⟨fun c => conflict c px pz,fun c => conflict c qx qz⟩).2.1
  have each (x) (px : P.pass 0 x l) (qx : Q.pass 0 x r) (eq : halves t x = i) :
      ∃! z, z ∈ side univ (halves t) i ∧ P.pass 0 z l ∧ Q.pass 0 z r := by
    refine ⟨x,⟨mem_filter.mpr ⟨mem_univ _,eq⟩,px,qx⟩,?_⟩
    rintro z ⟨hz,pz,qz⟩
    by_contra bad
    exact separate bad pz qz px qx ((mem_filter.mp hz).2.trans eq.symm)
  obtain ⟨x,z,ne,px,qx,pz,qz⟩ := tr.outputs sp l r
  have opposite := separate ne px qx pz qz
  by_cases test : halves t x = i
  · exact each x px qx test
  · have d : ∀ a b c : Bool, a ≠ b → a ≠ c → b=c := by decide
    exact each z pz qz (d _ _ _ opposite test)

theorem Trials.valid (h : Primes p q) (sp : Spectral A B)
    (tr : Trials B y P Q t) (lc : ∀ x, (P.tail 0 x).card=u) (rc : ∀ x, (Q.tail 0 x).card=v)
    (j : Bool) : Valid P Q (side univ (halves t) j) 0 0 u v := by
  refine ⟨fun x _ => lc x,fun x _ => rc x,
    (tr.half_exact h sp j).size (fun x _ => lc x) (fun x _ => rc x),?_⟩
  intro x hx z hz ne
  by_contra! non
  exact (tr.different h sp ne non).2.1 ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)

theorem Trials.opening_data (h : Primes p q) (sp : Spectral A B)
    (tr : Trials B y P Q t) (lc : ∀ x, (P.tail 0 x).card=u) (rc : ∀ x, (Q.tail 0 x).card=v)
    (skip : ∀ x z, x ≠ z → PassTogether P Q x z → Refuses P 0 x z ∧ Refuses Q 0 x z) :
    Mutual P Q univ 0 0 u v (halves t) (label t (fun x => bit x.val)) := by
  refine ⟨tr.valid h sp lc rc,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,?_⟩
  intro x _ z _ d a b
  have ne : x ≠ z := fun e => d (congrArg (halves t) e)
  exact ⟨(tr.different h sp ne ⟨a,b⟩).2.2,skip x z ne ⟨a,b⟩⟩

theorem Trials.population (h : Primes p q) (sp : Spectral A B)
    (tr : Trials B y P Q t) (lc : ∀ x, (P.tail 0 x).card=u) (rc : ∀ x, (Q.tail 0 x).card=v) :
    A.card=2*p^u*q^v := by
  have sum := split_card univ (halves t)
  rw [(tr.valid h sp lc rc false).size,(tr.valid h sp lc rc true).size,card_univ,
    Fintype.card_coe,← two_mul,← mul_assoc] at sum
  exact sum.symm

end OrderFour.Selections
