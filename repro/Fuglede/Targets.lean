import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
namespace Fuglede

def Spectral {N : ℕ} [NeZero N] (A B : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ A.card = B.card ∧
    ∀ ξ ∈ B, ∀ η ∈ B, ξ ≠ η →
      ∑ x ∈ A, ZMod.stdAddChar (x * (ξ - η)) = 0

def Tiles {N : ℕ} [NeZero N] (A T : Finset (ZMod N)) : Prop :=
  ∀ x : ZMod N, ∃! z : {a // a ∈ A} × {t // t ∈ T}, z.1.val + z.2.val = x

end Fuglede
