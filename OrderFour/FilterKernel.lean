import OrderFour.Partitions

/- Section 4. A Gram kernel proof of the filtering calculation. A
packet stores its row set, its surviving columns, and the product
of the sizes of the odd lines that have been tested on its route.
No square roots of the multipliers are needed. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Filtering
open Rect Finset
variable {N : ℕ} {A B R S T H : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

structure Packet (N : ℕ) where
  rows : Finset (ZMod N)
  live : Finset (ZMod N)
  factor : ℕ

def kernel (F : ZMod N → ZMod N → ℂ) (d : Packet N) (u v : ZMod N) :=
  if u ∈ d.live ∧ v ∈ d.live then (d.factor:ℂ) * corr F d.rows u v else 0

/-- A complete line can be filtered by any permutation of its
letters. This identity compares one matched output with its input. -/
theorem matched (f : Flat A B F) (rank : RankOne F R T) (sub : S ⊆ R)
    (l : H ⊆ T) (s k : ℕ) (num : s*S.card=R.card) :
    kernel F ⟨S,H,s*k⟩ = kernel F ⟨R,H,k⟩ := by
  funext u v
  simp only [kernel]
  split
  next both =>
    by_cases ne : R.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have eq (C : Finset (ZMod N)) (le : C ⊆ R) :
          corr F C u v = (C.card:ℂ) * (F z u * star (F z v)) := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl fun _ hx =>
          proportional f rank (le hx) hz (l both.1) (l both.2)
      rw [eq S sub,eq R Subset.rfl,← num,Nat.cast_mul,Nat.cast_mul]
      ring
    · have er := not_nonempty_iff_eq_empty.mp ne
      have es : S=∅ := by simpa [er] using sub
      simp [er,es,corr]
  next => rfl

theorem rows {U V : Finset (ZMod N)} (sep : Disjoint U V) (k : ℕ) :
    kernel F ⟨U,H,k⟩ + kernel F ⟨V,H,k⟩ = kernel F ⟨U ∪ V,H,k⟩ := by
  funext u v
  simp only [kernel,Pi.add_apply,corr,sum_union sep,mul_add]
  split <;> simp

/-- In a restoration H is common to the two row halves. Off the
diagonal input blocks the missing term is exactly zero by saturation. -/
theorem columns {U V : Finset (ZMod N)} (f : Flat A B F)
    (hu : Saturated A B F R U) (hv : Saturated A B F R V)
    (sep : Disjoint U V) (k : ℕ) :
    kernel F ⟨R,H ∩ U,k⟩ + kernel F ⟨R,H ∩ V,k⟩ = kernel F ⟨R,H ∩ (U ∪ V),k⟩ := by
  funext u v
  have nu (h : u ∈ U) : u ∉ V := disjoint_left.mp sep h
  have nv (h : v ∈ U) : v ∉ V := disjoint_left.mp sep h
  by_cases uu : u ∈ U
  · by_cases vu : v ∈ U
    · simp [kernel,uu,vu,nu uu,nv vu]
    by_cases vv : v ∈ V
    · have zer := hv.outside f vv (hu.cols uu) (nu uu)
      simp [kernel,zer]
    · simp [kernel,vu,vv]
  · by_cases vu : v ∈ U
    · by_cases uv : u ∈ V
      · have zer := hu.outside f vu (hv.cols uv) uu
        simp [kernel,zer]
      · simp [kernel,uu,uv]
    · simp [kernel,uu,vu]

theorem switch {U V C D : Finset (ZMod N)} (f : Flat A B F)
    (hu : Saturated A B F R U) (hv : Saturated A B F R V)
    (sep : Disjoint U V) (r : R=C ∪ D) (dis : Disjoint C D)
    (l : H ⊆ U ∪ V) (k : ℕ) :
    kernel F ⟨R,H ∩ U,k⟩ + kernel F ⟨R,H ∩ V,k⟩ =
      kernel F ⟨C,H,k⟩ + kernel F ⟨D,H,k⟩ := by
  rw [columns f hu hv sep,inter_eq_left.mpr l,rows dis,r]

end OrderFour.Filtering
