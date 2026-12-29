import OrderFour.OneColour
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable [NeZero p] {π : ZMod N →+* ZMod (p^a)} {j : Fin a}

variable {n c : ℕ} [NeZero n] {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N}
variable {i : ι} {L : ZMod n}

def HasLine (M q b : ℕ) (A B D R : Finset (ZMod N)) (e : Bool)
    (P Q : ι → Finset (ZMod N)) (i : ι) (π : ZMod N →+* ZMod (p^a)) (j : Fin a) :=
  ∃ (r : Fin p → ι) (_d : Band A B D R (univ.biUnion fun k => Q (r k)) M q b e π j)
      (τ : Equiv.Perm (Fin p)), (∃ k, r k=i) ∧ Function.Injective r ∧
        ∀ k, P (r k)=R ∧ Q (r k)=part π (univ.biUnion fun k => Q (r k)) j (τ k)

theorem take_line (hp : p.Prime) (co : Nat.Coprime p q) {m : ℕ}
    (sz : n=p^(j.val+1)*q^m) (π : ZMod N →+* ZMod (p^a))
    (sub : R ⊆ D)
    (left : ∀ x ∈ R, ∀ z ∈ R, prefixOf (digitsOf π x) j.rev.val =
      prefixOf (digitsOf π z) j.rev.val)
    (other : ∀ x ∈ R, ∀ z ∈ R, Same q (b-m) x z)
    (rep : ∀ i, f i ∈ Q i)
    (s : ∀ i, Saturated A B (twisted (shearPhase e)) (P i) (Q i))
    (marks : ∀ a : Fin p, ∃ r, P r=R ∧ (a=0 → r=i) ∧
      (∀ y ∈ Q r, (y.val:ZMod n)=L+a.val • (↑(n/p):ZMod n)))
    (sig : RankOne (vertical M e) R B) :
    HasLine M q b A B D R e P Q i π j := by
  choose r active first loc using marks
  have inside : (univ.biUnion fun k => Q (r k)) ⊆ B := by
    intro y hy
    obtain ⟨l,_,e⟩ := mem_biUnion.mp hy
    exact (s _).cols e
  have sat (i) : Saturated A B (twisted (shearPhase e)) R (Q (r i)) := by
    rw [← active i];exact s _
  obtain ⟨line,τ,align⟩ := realize (b:=b) hp co sz π sub left other r rep loc sat
    (fun _ hx _ hz _ hy _ hw => sig _ hx _ hz _ (inside hy) _ (inside hw))
  have pn : p ∣ n := by rw [sz];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  refine ⟨r,line,τ,⟨0,first _ rfl⟩,?_,fun k => ⟨active k,align k⟩⟩
  intro x y eq
  exact orbit_ne hp pn L ((loc x _ (rep _)).symm.trans
    (by rw [eq];exact loc y _ (rep _)))

end OrderFour.Advance
