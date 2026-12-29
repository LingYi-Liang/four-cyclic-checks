import OrderFour.OtherWave
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}
open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}
variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}
variable (t : Interior M A B D e P Q f π ρ j k)
variable {t}
variable [Fintype ι] {u : Fin p} {s : Fin q}
open Changes
variable (g : ManyColours t i)

variable {L H : ZMod (index p q j k)} {l n o : ι} {g : ManyColours t i}
variable {p' q' : ℕ} {α : ZMod N → Fin p'} {β : ZMod N → Fin q'}
variable {x' z' : ZMod N}
variable (c : EmptyComparison g l n L H)

omit [Fintype ι] in
theorem Joint.flip_pair (h : Joint t x z) : Joint t z x :=
  ⟨h.hz,h.hx,h.left.symm,h.right.symm⟩

omit [Fintype ι] in
theorem Detected.flip_pair (h : Detected t y w x z) : Detected t y w z x := by
  refine ⟨h.1.flip_pair,h.2.1.symm,?_⟩
  rw [contrast,contrast,mul_comm,mul_comm (colourSign M e z w)]
  exact h.2.2

omit [Fintype ι] in
theorem Twin.turn (h : Twin t l n) : Twin t n l := by
  obtain ⟨x,z,u,v,k,d,s⟩ := h
  exact ⟨x,z,u,v,k,d.symm,s.symm⟩

omit [NeZero p] [NeZero q] [Fintype ι] in
theorem HalfWave.outside (a : HalfWave t m L x z) (hz' : z' ∈ D) (nz' : z' ∉ P m)
    {u} (hu : u ∈ P m) : colour t.eq u≠colour t.eq z' :=
  fun e => nz' ((t.saturated_colour a.group hz').mpr (mem_image.mpr ⟨u,hu,e⟩))

omit [Fintype ι] in
theorem HalfWave.cross_fork (a : HalfWave t m L x z)
    (d : Detected t (f l) (f n) x z)
    (d' : Detected t (f l) (f n) x' z') (h : x' ∈ P m) (k : z' ∉ P m) :
    Twin t l n := by
  rcases cover_two a.hx a.hz a.diff (t.proper a.group a.proper).2 x' h with u|u
  · exact ⟨x,z,x',z',⟨d.1,d'.1,u.symm,d.2.1,d'.2.1,a.outside d'.1.hz k a.hz⟩,d.2.2,d'.2.2⟩
  exact ⟨z,x,x',z',⟨d.1.flip_pair,d'.1,u.symm,d.2.1.symm,d'.2.1,a.outside d'.1.hz k a.hx⟩,
    d.flip_pair.2.2,d'.2.2⟩

omit [NeZero p] [NeZero q] [Fintype ι] in
theorem Identified.halves (a : Identified t m l n L x z) (perp : Perpendicular t l L β) :
    ∃ r, (∀ u ∈ D, r u=false ↔ u ∈ P m) ∧
      (∀ b, Balanced (side D r b) β) ∧ ∀ b, (side D r b).Nonempty := by
  obtain ⟨r,s,gate,h,f⟩ := a.1.split
  obtain ⟨one,two⟩ := perp _ _ _ a.1 a.2.1
  rw [← f] at two
  rw [← h] at one
  refine ⟨r,?_,?_,fun b => (gate.rows b).nr⟩
  · intro u hu;rw [← h,half,mem_filter];simp [hu]
  rintro (_|_)
  · exact one
  exact two

omit [Fintype ι] in
theorem Identified.second (a : Identified t m l n L x z)
    (d : Detected t (f l) (f n) x z) (perp : Perpendicular t l L β)
    (cross : ∀ r : ZMod N → Bool, (∀ b, Balanced (side D r b) β) →
      (∀ b, (side D r b).Nonempty) → ∃ u v, Detected t (f l) (f n) u v ∧ r u≠r v) :
    Twin t l n := by
  obtain ⟨r,mem,b,h⟩ := a.halves perp
  obtain ⟨u,v,hit,diff⟩ := cross r b h
  by_cases c : r u=false
  · exact a.1.cross_fork d hit ((mem _ hit.1.hx).mp c)
      (fun e => diff (c.trans ((mem _ hit.1.hz).mpr e).symm))
  have v0 : r v=false := by
    revert c diff;cases r u <;> cases r v <;> decide
  exact a.1.cross_fork d hit.flip_pair ((mem _ hit.1.hz).mp v0)
    (fun e => c ((mem _ hit.1.hx).mpr e))

omit [Fintype ι] in
theorem visible_polarity {u v : ZMod N} (j : Joint t u v)
    (diff : polarity e M y w u≠polarity e M y w v) : Detected t y w u v := by
  have ne := mt polarity_eq.mpr diff
  refine ⟨j,?_,ne⟩
  intro c
  apply ne
  rw [contrast,contrast,same_sign t.eq e c,same_sign t.eq e c,sign_square,sign_square]

end OrderFour.Advance
