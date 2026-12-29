import OrderFour.FullDigit
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {N p q a b : ℕ} {B : Finset (ZMod N)}

variable [NeZero N] {d : ZMod N} {c : ℕ}

def Complete (p a : ℕ) (B : Finset (ZMod N)) (z : ZMod N) :=
  ∃ j : Fin a, addOrderOf z=p^(j.val+1) ∧ Full p B j.val

omit [NeZero N] in
theorem Full.bound {i : ℕ} (h : Full p B i) : p ≤ B.card := by
  obtain ⟨y,m,_,sep⟩ := h
  have inj : Function.Injective (fun k => (⟨y k,m k⟩ : ↥B)) := by
    intro k l eq
    exact sep _ _ (by rw [show y k=y l from congrArg (fun z : ↥B => z.val) eq])
  simpa using Fintype.card_le_of_injective _ inj

theorem Complete.zero [NeZero p] (hp : p.Prime) (t : Complete p a B d)
    (small : B.card < p^(positions p a B).card * p) : mask B d=0 := by
  obtain ⟨j,order,full⟩ := t
  rw [at_order,order]
  exact mem_iff.mp (full.forced hp small)

omit [NeZero N] in
theorem from_orbit {z v u : ZMod N} (hp : p.Prime)
    (kills : p^a • z = 0) (ord : addOrderOf v=p)
    (all : ∀ i : Fin p, ∃ y ∈ B, y.val • z = u+i.val • v) :
    Complete p a B z := by
  choose y mem ex using all
  have sep (i j : Fin p) (h : (y i).val ≡ (y j).val [MOD addOrderOf z]) : i=j := by
    have eq := nsmul_eq_nsmul_iff_modEq.mpr h
    rw [ex,ex,add_right_inj,nsmul_eq_nsmul_iff_modEq,ord] at eq
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using eq)
  obtain ⟨r,le,eq⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kills)
  cases r with
  | zero =>
    have e := sep ⟨0,hp.pos⟩ ⟨1,hp.one_lt⟩ (by rw [eq];simp [Nat.ModEq,Nat.mod_one])
    exact absurd (congrArg Fin.val e) (by decide : (0:ℕ)≠1)
  | succ r =>
    refine ⟨⟨r,le⟩,eq,y,mem,?_,fun i j h => sep _ _ (by rw [eq];exact h)⟩
    intro i j
    have zero : p • v=0 := ord ▸ addOrderOf_nsmul_eq_zero v
    have same (k : Fin p) : (p*(y k).val) • z = p • u := by
      rw [mul_smul,ex,smul_add,smul_comm p,zero,smul_zero,add_zero]
    have rel := nsmul_eq_nsmul_iff_modEq.mp ((same i).trans (same j).symm)
    rw [eq,pow_succ'] at rel
    exact rel.mul_left_cancel' hp.ne_zero

theorem step_order (hp : p.Prime) (dv : p ∣ N) :
    addOrderOf (↑(N/p) : ZMod N)=p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ne,k⟩ := canonical_step p hp dv
  exact addOrderOf_eq_prime (by rw [nsmul_eq_mul];exact k) ne

theorem projected {t : ZMod N} (hp : p.Prime) (eq : N=p^a*c)
    (cop : Nat.Coprime p c) (ord : addOrderOf t=p) (w : ZMod N)
    (all : ∀ i : Fin p, ∃ y ∈ B, c • (y*d)=c • (w+i.val • t)) :
    Complete p a B (c • d) := by
  have ok : p^a • (c • d)=0 := by
    rw [← mul_smul,← eq,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have ht : addOrderOf (c • t) = p := by
    have : Fact p.Prime := ⟨hp⟩
    apply addOrderOf_eq_prime
    · rw [smul_comm,← ord,addOrderOf_nsmul_eq_zero,smul_zero]
    · intro z
      have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr z
      rw [ord] at dv
      exact (hp.coprime_iff_not_dvd.mp cop) dv
  apply from_orbit hp ok ht (u:=c • w)
  intro i
  obtain ⟨y,mem,hy⟩ := all i
  have e : y.val • (c • d)=c • (y*d) := by
    rw [smul_comm,nsmul_eq_mul y.val,ZMod.natCast_zmod_val]
  exact ⟨y,mem,by rw [e,hy,smul_add,smul_comm c i.val]⟩

end OrderFour.Small
