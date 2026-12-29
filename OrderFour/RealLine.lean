import OrderFour.OrbitLetters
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

omit [NeZero p] [NeZero n] in
theorem shared {r : ℕ} (h : x.val ≡ z.val [MOD r^b]) : Same r b x z := by
  obtain ⟨k,hk⟩ := h.symm.dvd
  have cast := congrArg (fun u : ℤ => (u:ZMod N)) hk
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val,
    Nat.cast_pow] at cast
  exact ⟨_,cast⟩

/-- A line in an order-n coefficient table really varies over
all the last physical digits, after a possible permutation. -/
theorem realize (hp : p.Prime) (co : Nat.Coprime p q) {m : ℕ}
    (sz : n=p^(j.val+1)*q^m) (π : ZMod N →+* ZMod (p^a))
    (sub : R ⊆ D)
    (left : ∀ x ∈ R, ∀ z ∈ R, prefixOf (digitsOf π x) j.rev.val =
      prefixOf (digitsOf π z) j.rev.val)
    (other : ∀ x ∈ R, ∀ z ∈ R, Same q (b-m) x z)
    (r : Fin p → ι) (rep : ∀ i, f i ∈ Q i)
    (occ : ∀ i, ∀ y ∈ Q (r i), (y.val:ZMod n)=L+i.val • (↑(n/p):ZMod n))
    (sat : ∀ i, Saturated A B (twisted (shearPhase e)) R (Q (r i)))
    (signs : RankOne (vertical M e) R (univ.biUnion fun i => Q (r i))) :
    ∃ (_d : Band A B D R (univ.biUnion fun i => Q (r i)) M q b e π j)
      (τ : Equiv.Perm (Fin p)), ∀ i, Q (r i)=
        part π (univ.biUnion fun i => Q (r i)) j (τ i) := by
  let pick i := f (r i)
  have bij := assign hp π j sz (co.pow_right _) L pick (fun i => occ i _ (rep _))
  let τ := Equiv.ofBijective _ bij
  let U := univ.biUnion fun i => Q (r i)
  have pn : p ∣ n := by rw [sz];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have div : n/p=p^j.val*q^m := by rw [sz,pow_succ',mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  have v : p^j.val ∣ n/p := by rw [div];exact Nat.dvd_mul_right _ _
  have hq : q^m ∣ n/p := by rw [div];exact Nat.dvd_mul_left _ _
  have lo {l} (dv : l ∣ n/p) (y) (hy : y ∈ U) : y.val ≡ L.val [MOD l] := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    exact orbit_low dv pn i (occ i y hi)
  have bits (i) (y) (hy : y ∈ Q (r i)) : digitsOf π y j.val=τ i := by
    have same := (occ i y hy).trans (occ i _ (rep _)).symm
    rw [ZMod.natCast_eq_natCast_iff] at same
    have low := same.of_dvd (show p^(j.val+1) ∣ n by rw [sz];exact Nat.dvd_mul_right _ _)
    have e := from_mod (((cast_residue π _ j.isLt y).symm.trans low).trans
      (cast_residue π _ j.isLt (pick i)))
    exact (List.cons.inj e).1
  have cells (i) : Q (r i)=part π U j (τ i) := by
    ext y
    rw [part,mem_filter]
    constructor
    · exact fun hy => ⟨mem_biUnion.mpr ⟨i,mem_univ _,hy⟩,bits _ _ hy⟩
    rintro ⟨hu,h⟩
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hu
    rw [← τ.injective ((bits k y hk).symm.trans h)]
    exact hk
  obtain ⟨x,hx⟩ := (sat 0).nr
  have anchor : pick 0 ∈ U := mem_biUnion.mpr ⟨0,mem_univ _,rep _⟩
  refine ⟨⟨sub,_,prefixOf (digitsOf π (pick 0)) j.val,fun y hy => left _ hy _ hx,
    ?_,?_,?_,signs⟩,τ,cells⟩
  · intro y hy
    have m := (lo v y hy).trans (lo v _ anchor).symm
    exact from_mod (((cast_residue π _ j.isLt.le y).symm.trans m).trans
      (cast_residue π _ j.isLt.le (pick 0)))
  · intro u hu z hz y hy w hw
    have hh : Same q m y w := shared ((lo hq y hy).trans (lo hq w hw).symm)
    exact (other u hu z hz).product hh (by omega)
  · intro i
    obtain ⟨k,rfl⟩ := τ.surjective i
    rw [← cells];exact sat k

end OrderFour.Advance
