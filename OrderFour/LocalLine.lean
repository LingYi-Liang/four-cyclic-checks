import OrderFour.SolidMove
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
theorem local_line (hp : p.Prime) (co : Nat.Coprime p q) {m : ℕ}
    (sz : n=p^(j.val+1)*q^m) (π : ZMod N →+* ZMod (p^a))
    (sub : R ⊆ D)
    (left : ∀ x ∈ R, ∀ z ∈ R, prefixOf (digitsOf π x) j.rev.val =
      prefixOf (digitsOf π z) j.rev.val)
    (other : ∀ x ∈ R, ∀ z ∈ R, Same q (b-m) x z)
    (rep : ∀ i, f i ∈ Q i)
    (s : ∀ i, Saturated A B (twisted (shearPhase e)) (P i) (Q i))
    (marks : ∀ a : Fin p, ∃ r, P r=R ∧ Q r ⊆ T ∧ (a=0 → r=i) ∧
      (∀ y ∈ Q r, (y.val:ZMod n)=L+a.val • (↑(n/p):ZMod n)))
    (sig : RankOne (vertical M e) R T) :
    HasLine M q b A B D R e P Q i π j := by
  choose r active subs first loc using marks
  have inside : (univ.biUnion fun k => Q (r k)) ⊆ T := by
    intro y hy
    obtain ⟨l,_,e⟩ := mem_biUnion.mp hy
    exact subs l e
  have sat (i) : Saturated A B (twisted (shearPhase e)) R (Q (r i)) := by
    rw [← active i];exact s _
  obtain ⟨line,τ,align⟩ := realize (b:=b) hp co sz π sub left other r rep loc sat
    (fun _ hx _ hz _ hy _ hw => sig _ hx _ hz _ (inside hy) _ (inside hw))
  have pn : p ∣ n := by rw [sz];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  refine ⟨r,line,τ,⟨0,first _ rfl⟩,?_,fun k => ⟨active k,align k⟩⟩
  intro x y eq
  exact orbit_ne hp pn L ((loc x _ (rep _)).symm.trans
    (by rw [eq];exact loc y _ (rep _)))


omit [NeZero p] [NeZero n] in
theorem pair_profile (eq : N=4*M) (e : Bool)
    (hx : colour eq x=colour eq z ∨ colour eq x=colour eq w)
    (hy : colour eq y=colour eq z ∨ colour eq y=colour eq w)
    {s u : ZMod N}
    (v : colourSign M e z s * colourSign M e w s =
      colourSign M e z u * colourSign M e w u) :
    colourSign M e x s * colourSign M e y s =
      colourSign M e x u * colourSign M e y u := by
  rcases hx with h|h <;> rcases hy with g|g <;>
    rw [same_sign eq e h s,same_sign eq e g s,same_sign eq e h u,same_sign eq e g u]
  · rw [sign_square,sign_square]
  · exact v
  · rwa [mul_comm,mul_comm (colourSign M e w u)]
  · rw [sign_square,sign_square]

omit [NeZero p] [NeZero n] in
theorem selected_profile (eq : N=4*M) (odd : Odd M) (e : Bool)
    (covers : ∀ x ∈ R, colour eq x=colour eq z ∨ colour eq x=colour eq w)
    (fixed : ∀ s ∈ T, colourSign M e z s * colourSign M e w s =
      colourSign M e z y * colourSign M e w y) :
    RankOne (vertical M e) R T := by
  intro a ha b hb s hs u hu
  exact (vertical_cross eq odd _ _ _ _ _).mpr
    (pair_profile eq e (covers _ ha) (covers _ hb) ((fixed _ hs).trans (fixed _ hu).symm))

end OrderFour.Advance
