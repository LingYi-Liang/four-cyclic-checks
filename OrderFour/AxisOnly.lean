import OrderFour.Components

/- Eliminate all differences supported on just one primary axis.
The more general version first discards any components on which
every entry in the inner product has the same phase. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour
open Finset Tiling
variable {N m c : ℕ} [NeZero N] {B : Finset (ZMod N)} {d : ZMod N}

theorem remove_constant (zero : mask B d = 0) (s : ZMod N)
    (const : ∀ y ∈ B, y*s = 0) : mask B (d+s) = 0 := by
  refine Eq.trans (sum_congr rfl fun y hy => ?_) zero
  rw [mul_add,const y hy,add_zero]

theorem remove_phase (zero : mask B d = 0) {s : ZMod N}
    (const : ∀ y ∈ B, ∀ z ∈ B, (y-z)*s = 0) (hb : B.Nonempty) :
    mask B (d+s) = 0 := by
  obtain ⟨z,hz⟩ := hb
  have e : mask B (d+s) = mask B d * ZMod.stdAddChar (z*s) := by
    unfold mask
    rw [sum_mul]
    refine sum_congr rfl fun y hy => ?_
    have hyz := const _ hy _ hz
    rw [sub_mul,sub_eq_zero] at hyz
    rw [mul_add,hyz,AddChar.map_add_eq_mul]
  rw [e,zero,zero_mul]

theorem strip_constant (eq : N=m*c) (cop : Nat.Coprime m c) (hb : B.Nonempty)
    (zero : mask B d = 0)
    (const : ∀ y ∈ B, ∀ z ∈ B, m • ((y-z)*d) = 0) : mask B (c • d) = 0 := by
  have : NeZero (m*c) := ⟨eq ▸ NeZero.ne N⟩
  let e := ZMod.chineseRemainder cop
  let j := e.symm ((c:ZMod m),(1:ZMod c))
  let n := j.val
  have hj : (n:ZMod (m*c)) = j := ZMod.natCast_zmod_val _
  have f : (n:ZMod m) = c := by
    have h := congrArg (fun x => (e x).1) hj
    simpa [e] using (show ((e (n : ZMod (m*c))).1) = c from
      h.trans (congrArg Prod.fst (e.apply_symm_apply _)))
  have g : (n:ZMod c) = 1 := by
    have h := congrArg (fun x => (e x).2) hj
    simpa [e] using (show ((e (n : ZMod (m*c))).2) = 1 from
      h.trans (congrArg Prod.snd (e.apply_symm_apply _)))
  have cn : Nat.Coprime n N := by
    rw [eq,Nat.coprime_mul_iff_right]
    constructor
    · have hnm := (ZMod.natCast_eq_natCast_iff _ _ _).mp f
      change n.gcd m = 1
      rw [Nat.gcd_comm,Nat.gcd_rec,show n%m=c%m from hnm,← Nat.gcd_rec]
      exact cop
    · have hnc := (ZMod.natCast_eq_natCast_iff n 1 c).mp (by simpa using g)
      change n.gcd c = 1
      rw [Nat.gcd_comm,Nat.gcd_rec,show n%c=1%c from hnc,← Nat.gcd_rec]
      exact Nat.gcd_one_right _
  have he := unit_invariance zero n cn
  have kill (y) (hy : y ∈ B) (z) (hz : z ∈ B) :
      (y-z)*(c • d - n • d)=0 := by
    have he' : ((c:ZMod N) - (n:ZMod N)) * ((y-z)*d) = 0 := by
      have dv : (m:ℤ) ∣ (c:ℤ)-n :=
        Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using f))
      obtain ⟨r,hr⟩ := dv
      have h := congrArg (fun i : ℤ => (i:ZMod N)) hr
      have v : (c:ZMod N) - n = (m:ZMod N) * (r:ZMod N) := by simpa using h
      rw [v,mul_comm (m:ZMod N),mul_assoc,← nsmul_eq_mul,const _ hy _ hz,mul_zero]
    rw [nsmul_eq_mul,nsmul_eq_mul,← sub_mul,mul_left_comm]
    exact he'
  simpa using remove_phase he kill hb

end OrderFour
