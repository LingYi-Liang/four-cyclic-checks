import OrderFour.TheoremOne
set_option autoImplicit false
noncomputable section
namespace OrderFour.Statement
open Finset Tiling
open scoped Classical
variable {N p q a b d : ℕ} {X Y : Finset (ZMod N)}


/-- Every divisor gives an interval against an equally spaced spectrum. -/
theorem interval_pair [NeZero N] {m : ℕ} (dv : m ∣ N) :
    ∃ X Y : Finset (ZMod N), Spectral X Y ∧ Y.card=m := by
  have pos := NeZero.pos N
  have le := Nat.le_of_dvd pos dv
  obtain ⟨k,hk⟩ := dv
  have hm : m>0 := Nat.pos_of_mul_pos_right (hk ▸ pos : 0<m*k)
  have kp : 0<k := Nat.pos_of_mul_pos_left (hk ▸ pos : 0<m*k)
  let a := fun i : ℕ => (i:ZMod N)
  let b := fun i : ℕ => ((k*i:ℕ):ZMod N)
  let X := (range m).image a
  let Y := (range m).image b
  have inj : Set.InjOn a ↑(range m) := by
    intro i hi j hj h
    have z := congrArg ZMod.val h
    unfold a at z
    rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le le),
        ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le le)] at z
    exact z
  have k0 (i) (hi : i ∈ range m) : k*i<N := by
    rw [hk,mul_comm m];exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) kp
  have card : Y.card=m := by
    unfold Y
    rw [card_image_of_injOn,card_range]
    intro i hi j hj h
    have z := congrArg ZMod.val h
    unfold b at z
    rw [ZMod.val_natCast_of_lt (k0 i hi),ZMod.val_natCast_of_lt (k0 j hj)] at z
    exact Nat.mul_left_cancel kp z
  have cx : X.card=m := (card_image_of_injOn inj).trans (card_range m)
  have killed (y) (hy : y ∈ Y) : m • y=0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    unfold b
    rw [nsmul_eq_mul,← Nat.cast_mul,← mul_assoc,← hk,Nat.cast_mul,ZMod.natCast_self,zero_mul]
  refine ⟨X,Y,⟨card_pos.mp (by rw [cx];exact hm),cx.trans card.symm,?_⟩,card⟩
  intro y hy z hz ne
  have term (i : ℕ) : ZMod.stdAddChar (a i*(y-z))=ZMod.stdAddChar (y-z)^i := by
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  have val := geom_sum_mul (ZMod.stdAddChar (y-z)) m
  rw [← AddChar.map_nsmul_eq_pow,smul_sub,killed y hy,killed z hz,sub_self,
    AddChar.map_zero_eq_one,sub_self] at val
  have nz : ZMod.stdAddChar (y-z)≠1 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N:=N))]
    exact fun t => ne (sub_eq_zero.mp (ZMod.injective_stdAddChar t))
  rw [show X=(range m).image a from rfl,sum_image inj]
  simp_rw [term]
  exact (mul_eq_zero.mp val).resolve_right (sub_ne_zero.mpr nz)

variable [NeZero p] [NeZero q]

/-- The hypotheses used for the finite theorem are realized for
every permitted pair of exponents, including the middle range. -/
theorem realised (h : Primes p q) {u v : ℕ} (hu : u≤a) (hv : v≤b) :
    ∃ X Y : Finset (ZMod (4*p^a*q^b)),
      FourierPair X Y ∧ Y.card=2*p^u*q^v ∧ Y.card%4=2 ∧
        uniqueSums X (digits p q a b Y) := by
  have d : 2*p^u*q^v ∣ 4*p^a*q^b :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (by decide) (pow_dvd_pow p hu)) (pow_dvd_pow q hv)
  obtain ⟨X,Y,sp,size⟩ := interval_pair d
  have op := Nat.coprime_two_left.mp h.cp
  have oq := Nat.coprime_two_left.mp h.cq
  have m : Odd (p^u*q^v) := op.pow.mul oq.pow
  have two : Y.card%4=2 := by
    rw [size,mul_assoc];rw [Nat.odd_iff] at m;omega
  refine ⟨X,Y,(spectral_iff two).mpr sp,size,two,?_⟩
  rw [specified_digits h]
  exact (Paper.finite h).common Y two X sp

end OrderFour.Statement
