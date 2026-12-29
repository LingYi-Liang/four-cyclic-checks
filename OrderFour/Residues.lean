import OrderFour.Orbit
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {N p q a b : ℕ} {B : Finset (ZMod N)}

def bucket (p : ℕ) (B : Finset (ZMod N)) (i n : ℕ) :=
  B.filter fun y => y.val ≡ n [MOD p^i]

def countAt (B : Finset (ZMod N)) (k : ℕ) (x : ZMod k) : ℤ :=
  ((B.filter fun y => (y.val : ZMod k)=x).card : ℤ)

theorem at_nat (B : Finset (ZMod N)) (p i n : ℕ) :
    countAt B (p^i) n = ((bucket p B i n).card : ℤ) := by
  simp only [countAt,bucket,ZMod.natCast_eq_natCast_iff]

theorem count_zero {k : ℕ} [NeZero k]
    (e : Polynomial.aeval (root k) (maskPoly B)=0) :
    coeff (countAt B k) 1=0 := by
  have pr : IsPrimitiveRoot (ZMod.stdAddChar (1:ZMod k)) k := by
    simpa only [ZMod.addOrderOf_one] using primitiveChar (1:ZMod k)
  have H := transfer (NeZero.pos k) (primitive (NeZero.pos k)) pr e
  have he := Finset.sum_fiberwise_of_maps_to' (s:=B) (t:=univ)
    (g:=fun y => (y.val:ZMod k)) (fun _ _ => mem_univ _) (ZMod.stdAddChar (N:=k))
  have equal : coeff (countAt B k) 1 = Polynomial.aeval (ZMod.stdAddChar (1:ZMod k)) (maskPoly B) := by
    simpa [coeff,countAt,nsmul_eq_mul,maskPoly,map_sum,← AddChar.map_nsmul_eq_pow] using he
  exact equal.trans H

theorem periodic_count [NeZero p] (hp : p.Prime) {j : Fin a} (z : j ∈ positions p a B)
    (x : ZMod (p^(j.val+1))) (u : ℕ) :
    countAt B _ x = countAt B _ (x+u • (↑(p^j.val : ℕ) : ZMod (p^(j.val+1)))) := by
  let k := p^(j.val+1)
  let t := (↑(p^j.val : ℕ) : ZMod k)
  have pr : p ∣ k := dvd_pow_self _ (by omega)
  have h : t = ↑(k/p) := by
    rw [show k/p=p^j.val by unfold k; rw [pow_succ,Nat.mul_div_cancel _ hp.pos]]
  have e := canonical_step p hp pr
  rw [← h] at e
  have ck := count_zero (mem_iff.mp z)
  have law := (Contrast.compare (countAt B k) [t] (by
    intro l pl dl
    have le := pl.dvd_of_dvd_pow dl
    have eq := ((Nat.dvd_prime hp).mp le).resolve_left pl.ne_one
    subst l
    exact ⟨_,by simp,e.2⟩) (by simp [e.1])).mp ck
  have each (y : ZMod k) : countAt B _ y=countAt B _ (y+t) := by
    exact sub_eq_zero.mp (congrFun law y)
  change countAt B _ x = countAt B _ (x+u • t)
  induction u with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,← add_assoc]
    exact ih.trans (each _)

theorem uniform [NeZero p] (hp : p.Prime) {j : Fin a} (z : j ∈ positions p a B)
    (n m : ℕ) (rel : n ≡ m [MOD p^j.val]) :
    (bucket p B (j.val+1) n).card=(bucket p B (j.val+1) m).card := by
  have up (x y : ℕ) (le : x≤y) (r : x ≡ y [MOD p^j.val]) :
      (bucket p B (j.val+1) x).card=(bucket p B (j.val+1) y).card := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp r
    have s : x+k*p^j.val=y := by rw [mul_comm,← hk,Nat.add_sub_of_le le]
    have h := periodic_count hp z x k
    rw [nsmul_eq_mul,← Nat.cast_mul,← Nat.cast_add,s,at_nat,at_nat] at h
    exact Int.ofNat_inj.mp h
  rcases Nat.le_total n m with h|h
  · exact up n m h rel
  · exact (up m n h rel.symm).symm

end OrderFour.Small
