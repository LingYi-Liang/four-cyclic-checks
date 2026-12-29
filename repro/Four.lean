import Independent
import OrderFour.PeriodicGrid
import OrderFour.Examples

/- Closed proofs of the separate, Mathlib-based targets. -/
set_option autoImplicit false
namespace CheckPaper

theorem allConclusions : Independent.FinitePaper := by
  intro p q a b _ _ hp hq odd pq _ _ Y two has
  exact OrderFour.Statement.theorem_one hp hq odd pq Y two has

theorem shared : Independent.CommonPaper := by
  intro p q a b _ _ hp hq odd pq _ _ Y two
  let h : OrderFour.Primes p q := ⟨hp,hq,odd,pq⟩
  have e := OrderFour.Paper.fixed_spectrum h Y two
  rw [← OrderFour.Statement.specified_digits h] at e
  exact e

theorem attained : Independent.RealisedPaper := by
  intro p q a b _ _ hp hq odd pq _ _ u hu v hv
  exact OrderFour.Statement.realised ⟨hp,hq,odd,pq⟩ hu hv

theorem periodic : Independent.PeriodicPaper := by
  intro p q a b _ _ hp hq odd pq _ _ Ω Γ hm bound mass grid two orth
  exact OrderFour.Statement.periodic_grid hp hq odd pq hm bound mass grid two orth

theorem limitedLine : Independent.LineApplication := by
  intro p q a b _ _ hp hq odd pq _ _ Y two Ω hm hb mu spec
  exact ⟨_, OrderFour.Paper.periodic ⟨hp,hq,odd,pq⟩ Y two Ω hm hb mu spec.2.1⟩

end CheckPaper
