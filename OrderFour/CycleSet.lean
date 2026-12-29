import OrderFour.BelowSum
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {N p q a b : ℕ} {B : Finset (ZMod N)}

variable [NeZero N] {d : ZMod N} {c : ℕ}

structure RingSet (q : ℕ) (U : Finset (ZMod N)) (d : ZMod N) : Prop where
  size : U.card=q
  order : ∀ x ∈ U, ∀ z ∈ U, x ≠ z → addOrderOf ((x-z)*d)=q

theorem Cycle.extract (hq : q.Prime) (dv : q ∣ N) (z : mask B d=0)
    (orbit : Cycle q B d) : ∃ U ⊆ B, RingSet q U d ∧ mask (B \ U) d=0 := by
  obtain ⟨x,all⟩ := orbit
  choose y mem hy using all
  let t := (↑(N/q) : ZMod N)
  have ord := step_order hq dv
  have inj : Function.Injective y := by
    intro i j eq
    have e := (hy i).symm.trans ((congrArg (· * d) eq).trans (hy j))
    rw [add_right_inj,nsmul_eq_nsmul_iff_modEq,ord] at e
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using e)
  let U := univ.image y
  have sub : U ⊆ B := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact mem i
  have size : U.card=q := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have pr : IsPrimitiveRoot (ZMod.stdAddChar t) q := by
    have e := primitiveChar t
    rwa [show addOrderOf t=q from ord] at e
  have vanish : mask U d=0 := by
    rw [mask,sum_image inj.injOn]
    simp_rw [hy,AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow]
    rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun i => (ZMod.stdAddChar t)^i),
        pr.geom_sum_eq_zero hq.one_lt,mul_zero]
  refine ⟨U,sub,⟨size,?_⟩,?_⟩
  · intro u hu v hv ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rw [sub_mul,hy,hy]
    have : Fact q.Prime := ⟨hq⟩
    apply addOrderOf_eq_prime
    · have kill : q • t=0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ord)
      change q • (x+i.val • t - (x+j.val • t))=0
      rw [smul_sub,smul_add,smul_add,smul_comm q i.val,smul_comm q j.val,kill,
        smul_zero,smul_zero,sub_self]
    · rw [sub_ne_zero,ne_eq,add_right_inj,nsmul_eq_nsmul_iff_modEq,ord]
      intro he
      exact ne (congrArg y (Fin.ext (by
        simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using he)))
  · unfold mask at *
    rw [sum_sdiff_eq_sub sub,z,vanish,sub_zero]


theorem through (hp : p.Prime) (dv : p ∣ N) (u : ZMod N) (hu : u ∈ B)
    (period : differences [↑(N/p)] (tally B d)=0) :
    ∃ U ⊆ B, u ∈ U ∧ RingSet p U d := by
  let t := (↑(N/p) : ZMod N)
  have ord := step_order hp dv
  have same (k : ℕ) : tally B d (u*d+k • t)=tally B d (u*d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,← add_assoc]
      exact (sub_eq_zero.mp (congrFun period (u*d+k • t))).symm.trans ih
  have sol (i : Fin p) : ∃ y ∈ B, y*d=u*d+i.val • t ∧ (i.val=0 → y=u) := by
    by_cases z : i.val=0
    · exact ⟨u,hu,by rw [z,zero_smul,add_zero],fun _ => rfl⟩
    have pos := card_pos.mpr (show (B.filter (fun w => w*d=u*d)).Nonempty from
      ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩)
    obtain ⟨y,m,e⟩ := witness (show tally B d (u*d+i.val • t)≠0 by
      rw [same,tally];omega)
    exact ⟨y,m,e,fun e => (z e).elim⟩
  choose y mem ok using sol
  have hy (i) := (ok i).1
  have diff {i j : Fin p} (eq : u*d+i.val • t=u*d+j.val • t) : i=j := by
    rw [add_right_inj,nsmul_eq_nsmul_iff_modEq,ord] at eq
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using eq)
  have inj : Function.Injective y :=
    fun i j eq => diff ((hy i).symm.trans ((congrArg (· * d) eq).trans (hy j)))
  refine ⟨univ.image y,?_,mem_image.mpr ⟨⟨0,hp.pos⟩,mem_univ _,(ok _).2 rfl⟩,
    by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact mem i
  intro x hx z hz ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  have : Fact p.Prime := ⟨hp⟩
  rw [sub_mul,hy,hy]
  apply addOrderOf_eq_prime
  · have kill : p • t=0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ord)
    rw [smul_sub,smul_add,smul_add,smul_comm p i.val,smul_comm p j.val,kill,
      smul_zero,smul_zero,sub_self]
  · exact sub_ne_zero.mpr fun e => ne (congrArg y (diff e))

end OrderFour.Small
