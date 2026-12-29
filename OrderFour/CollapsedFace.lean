import OrderFour.TernaryLayout
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}


variable {n : ℕ} [NeZero q]

omit [NeZero N] [NeZero q] in
theorem collapsed_face (cop : Nat.Coprime 3 q) (size : n=3^a*q^b)
    {v : Bool → ℕ} (steps : siblings q b v)
    (rows : ∀ x ∈ D, atNode 3 a 0 x) :
    ∃ line : Bool → ZMod n, q • (line true-line false)=0 ∧
    (∀ i, ∀ x ∈ D, (x.val:ZMod n)=line i ↔ atNode q b (v i) x) ∧
    ((∃ b, n=q^b) ∨ ∃ a b, n=3^a*q^b ∧ ∃ l : ZMod n,
      (3:ℕ) • l=0 ∧ l≠0 ∧ ∀ i, ∀ x ∈ D, (x.val:ZMod n)≠line i+l) := by
  subst n
  let f := ZMod.chineseRemainder (cop.pow a b)
  let line (i) := f.symm (0,(v i:ZMod (q^b)))
  have zero (x) (hx : x ∈ D) : (x.val:ZMod (3^a))=0 :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (rows x hx)).trans (Nat.cast_zero)
  refine ⟨line,?_,?_,?_⟩
  · apply f.injective
    rw [map_nsmul,map_sub,show f (line true)=(0,(v true:ZMod (q^b))) from
      f.apply_symm_apply _,show f (line false)=(0,(v false:ZMod (q^b))) from
      f.apply_symm_apply _,map_zero]
    apply Prod.ext
    · change q • ((0:ZMod (3^a))-0)=0
      rw [sub_zero,smul_zero]
    change q • ((v true:ZMod (q^b))-(v false:ZMod (q^b)))=0
    rw [smul_sub,nsmul_eq_mul,nsmul_eq_mul,sub_eq_zero,← Nat.cast_mul,← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (steps _ _)
  · intro i x hx
    unfold line
    rw [← f.injective.eq_iff,map_natCast,RingEquiv.apply_symm_apply,Prod.ext_iff]
    change ((x.val:ZMod (3^a))=0 ∧ (x.val:ZMod (q^b))=v i) ↔ _
    rw [and_iff_right (zero x hx),ZMod.natCast_eq_natCast_iff]
    rfl
  by_cases e : a=0
  · exact Or.inl ⟨b,by rw [e,pow_zero,one_mul]⟩
  let k := 3^(a-1)
  have val : 3*k=3^a := by unfold k;rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have kn : (k:ZMod (3^a))≠0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    have pos : 0<k := by unfold k;positivity
    intro m
    have := Nat.le_of_dvd pos m
    omega
  refine Or.inr ⟨a,b,rfl,f.symm ((k:ZMod (3^a)),0),?_,?_,?_⟩
  · apply f.injective
    rw [map_nsmul,RingEquiv.apply_symm_apply,map_zero]
    apply Prod.ext
    · change (3:ℕ) • (k:ZMod (3^a))=0
      rw [nsmul_eq_mul,← Nat.cast_mul,val,ZMod.natCast_self]
    exact (show (3:ℕ) • (0:ZMod (q^b))=0 from smul_zero _)
  · intro h
    have t := congrArg f h
    rw [RingEquiv.apply_symm_apply,map_zero] at t
    exact kn (congrArg Prod.fst t)
  intro i x hx h
  have t := congrArg f h
  unfold line at t
  rw [map_natCast,map_add,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply] at t
  have m : (x.val:ZMod (3^a))=0+k := congrArg Prod.fst t
  rw [zero x hx,zero_add] at m
  exact kn m.symm

end OrderFour.Ternary
