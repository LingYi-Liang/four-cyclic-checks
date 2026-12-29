import OrderFour.Thin
import OrderFour.Lift
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {p q a b : ℕ} [NeZero p] [NeZero q]
variable {A B : Finset (Cyclic p q a b)} {h : Primes p q}

theorem Thin.hits (thin : Thin A B) (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (sp : Spectral A B) (two : B.card%4=2) : Hits h A B := by
  have size := squeeze h two (thin.bound h ha hb sp)
  have cap : B.card < p^(positions p a B).card * p := by
    rw [size,mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_left h.odd (pow_pos h.left.pos _)
  apply Strip.hits h _ sp.symm.1
  intro x hx y hy ne
  rcases axis_alternative h ha hb rfl (sp.symm.2.2 _ hx _ hy ne) with bin|full|qfull
  · exact Or.inl bin
  · exact Or.inr (Or.inl (full.zero h.left cap))
  · exact (thin _ hx _ hy ne qfull).elim

theorem results (sp : Spectral A B) (two : B.card%4=2) (u : Hits h A B) (v : Hits h B A) :
    Conclusion h A B := by
  obtain ⟨l,m,n⟩ := u.valuations sp
  obtain ⟨i,j,k⟩ := u.mirror sp
  exact ⟨u.dvd sp,u.exponents sp two,l.symm,m.symm,n.symm,i,j,k,u,v,u.tiles sp⟩

theorem pair (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (sp : Spectral A B) (two : B.card%4=2) (small : B.card<q) : Conclusion h A B :=
  results sp two ((of_card small).hits h ha hb sp two)
    ((of_card (sp.2.1.trans_lt small)).hits h ha hb sp.symm (by rw [sp.2.1];exact two))

theorem common (h : Primes p q) (ha : 0<a) (hb : 0<b)
    (two : B.card%4=2) (small : B.card<q) : ∀ X, Spectral X B → Tiles X (canonical h B) :=
  fun _ sp => ((of_card small).hits h ha hb sp two).tiles sp

theorem periodic (h : Primes p q) (ha : 0<a) (hb : 0<b) (two : B.card%4=2)
    (small : B.card<q) {Ω : Set ℝ} (hm : MeasurableSet Ω) (bound : Bornology.IsBounded Ω)
    (mu : MeasureTheory.volume Ω = 1)
    (orth : OrderFour.Line.Orthogonal Ω (OrderFour.Line.frequencies (1/B.card) B)) :
    OrderFour.Line.Tiling Ω (OrderFour.Line.translates (1/B.card) (canonical h B)) := by
  have hp : (0:ℝ) < B.card := by exact_mod_cast (show 0 < B.card by omega)
  exact OrderFour.Line.of_common hm bound mu (by positivity) (one_div_mul_cancel hp.ne') orth
    (common h ha hb two small)

end OrderFour.Small
