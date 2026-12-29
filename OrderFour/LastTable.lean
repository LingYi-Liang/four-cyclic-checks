import OrderFour.LocalPeriod
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast
variable {ι : Type} [Fintype ι] {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N}
variable {j : ℕ} [NeZero p]

variable {i k : ι} {digit : ZMod N → Fin p}

def label (p j : ℕ) (f : ι → ZMod N) (i : ι) : ZMod (p^(j+1)) := (f i).val

def grain (M p j : ℕ) (e : Bool) (P Q : ι → Finset (ZMod N)) (f : ι → ZMod N)
    (x z : ZMod N) : ZMod (p^(j+1)) → ℤ :=
  groupWeight (Rect.weight M e P Q f x z) (fun i => (f i).val)

/-- Positions after preliminary binary changes. Relevant states with
the same column label cannot share a row. 'Relevant' restricts to
the single depth and row parent of the comparison. -/
structure LastTable (M : ℕ) (A B : Finset (ZMod N)) (e : Bool) (P Q : ι → Finset (ZMod N))
    (f : ι → ZMod N) (j : ℕ) (digit : ZMod N → Fin p) (D : Finset (ZMod N)) where
  hp : p.Prime
  sp : Spectral A B
  eq : N=4*M
  odd : Odd M
  part : Partition A B (twisted (shearPhase e)) P Q
  repr : ∀ i, f i ∈ Q i
  order : ∀ x ∈ D, ∀ z ∈ D, digit x≠digit z → addOrderOf (4 • (x-z))=p^(j+1)
  group : ι → Prop
  relevant : ∀ x ∈ D, ∀ z ∈ D, digit x≠digit z →
    ∀ i, x ∈ P i → z ∈ P i → group i
  isolated : ∀ i, group i → ∀ k, group k → label p j f i=label p j f k →
    ∀ x ∈ P i, x ∈ P k → i=k

variable (t : LastTable M A B e P Q f j digit D)

include t

omit [NeZero p] in
theorem LastTable.only (dx : x ∈ D) (dz : z ∈ D) (ne : digit x ≠ digit z)
    (gi : t.group i) (hx : x ∈ P i) :
    grain M p j e P Q f x z (label p j f i) = Rect.weight M e P Q f x z i := by
  unfold grain groupWeight
  refine sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,rfl⟩) ?_
  intro k hk nk
  apply if_neg
  intro both
  have gk := t.relevant _ dx _ dz ne k both.1 both.2
  exact nk (t.isolated k gk i gi (mem_filter.mp hk).2 _ both.1 hx)

theorem LastTable.forced (dx : x ∈ D) (dz : z ∈ D) (ne : digit x ≠ digit z)
    (hx : x ∈ P i) (hz : z ∈ P i) (n : ℕ) :
    ∃ k, label p j f k=label p j f i+n • (↑(p^j:ℕ):ZMod (p^(j+1))) ∧ t.group k ∧
      x ∈ P k ∧ z ∈ P k ∧ (Q i).card=(Q k).card := by
  let v := label p j f i+n • (↑(p^j:ℕ):ZMod (p^(j+1)))
  have gi := t.relevant _ dx _ dz ne i hx hz
  have g : grain M p j e P Q f x z v = Rect.weight M e P Q f x z i :=
    (local_step t.hp t.sp t.eq t.odd t.part t.repr ((t.part.sat i).rows hx)
      ((t.part.sat i).rows hz) (fun h => ne (congrArg digit h))
      (t.order _ dx _ dz ne) (label p j f i) n).symm.trans (t.only dx dz ne gi hx)
  have occur : ∃ k, label p j f k=v ∧ x ∈ P k ∧ z ∈ P k := by
    by_contra! fail
    have gone : grain M p j e P Q f x z v=0 := by
      unfold grain groupWeight
      refine sum_eq_zero fun k hk => ?_
      exact if_neg (fun hit => fail k (mem_filter.mp hk).2 hit.1 hit.2)
    have a := weight_abs (Q:=Q) M e f hx hz
    rw [← g,gone,abs_zero] at a
    have pos := card_pos.mpr (t.part.sat i).nt
    omega
  obtain ⟨k,eq,mx,mz⟩ := occur
  have gk := t.relevant _ dx _ dz ne k mx mz
  refine ⟨k,eq,gk,mx,mz,?_⟩
  rw [← eq,t.only dx dz ne gk mx] at g
  have h := congrArg (fun u : ℤ => |u|) g
  rw [weight_abs _ _ _ mx mz,weight_abs _ _ _ hx hz] at h
  omega

theorem LastTable.propagate (sub : P i ⊆ D) (gk : t.group k)
    (hx : x ∈ P i) (hz : z ∈ P i) (ne : digit x≠digit z) (mx : x ∈ P k)
    (n : ℕ) (labelEq : label p j f k=label p j f i+n • (↑(p^j:ℕ):ZMod (p^(j+1)))) :
    z ∈ P k ∧ Rect.weight M e P Q f x z k = Rect.weight M e P Q f x z i := by
  have dx := sub hx
  have dz := sub hz
  have gi := t.relevant _ dx _ dz ne i hx hz
  obtain ⟨l,eq,gl,lu,lv,_⟩ := t.forced dx dz ne hx hz n
  have kl := t.isolated k gk l gl (labelEq.trans eq.symm) x mx lu
  subst l
  refine ⟨lv,?_⟩
  rw [← t.only dx dz ne gk mx,← t.only dx dz ne gi hx,labelEq]
  exact (local_step t.hp t.sp t.eq t.odd t.part t.repr ((t.part.sat i).rows hx)
    ((t.part.sat i).rows hz) (fun h => ne (congrArg digit h))
    (t.order _ dx _ dz ne) (label p j f i) n).symm

end OrderFour.Advance
