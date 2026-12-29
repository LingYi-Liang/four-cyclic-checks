import OrderFour.ResidueDigits
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}


variable {I J : Type} {n : ℕ}

def siblings (p a : ℕ) (u : I → ℕ) :=
  ∀ i j, p*u i ≡ p*u j [MOD p^a]

theorem siblings.lower {u : I → ℕ} (f : ∀ i j, u i ≡ u j [MOD p^a]) :
    siblings p (a+1) u := by
  intro i j
  rw [pow_succ']
  exact (f i j).mul_left' p

theorem siblings.kids (h : ℕ) (u : I → Fin p) :
    siblings p (a+1) (fun i => child p a h (u i)) :=
  siblings.lower fun _ _ => (child_before _ _ _ _).trans (child_before _ _ _ _).symm

omit [NeZero N] in
theorem crt_face [Nonempty I] [Nonempty J] (cop : Nat.Coprime p q)
    (size : n=p^a*q^b) {u : I → ℕ} {v : J → ℕ}
    (lu : siblings p a u) (lv : siblings q b v) :
    ∃ g : Face p q n I J, ∀ i j, ∀ x : ZMod N,
      (x.val:ZMod n)=g.cell i j ↔ atNode p a (u i) x ∧ atNode q b (v j) x := by
  subst n
  let P := ZMod (p^a)
  let Q := ZMod (q^b)
  let f := ZMod.chineseRemainder (cop.pow a b)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  let base : P × Q := (u i₀,v j₀)
  let R : I → P × Q := fun i => ((u i:P)-(u i₀:P),0)
  let C : J → P × Q := fun j => (0,(v j:Q)-(v j₀:Q))
  have rp (i) : p • f.symm (R i)=0 := by
    apply f.injective
    rw [map_nsmul,RingEquiv.apply_symm_apply,map_zero]
    apply Prod.ext
    · change p • ((u i:ZMod (p^a))-(u i₀:ZMod (p^a)))=0
      rw [smul_sub,nsmul_eq_mul,nsmul_eq_mul,sub_eq_zero,← Nat.cast_mul,← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (lu i i₀)
    exact (show p • (0:ZMod (q^b))=0 from smul_zero p)
  have cp (j) : q • f.symm (C j)=0 := by
    apply f.injective
    rw [map_nsmul,RingEquiv.apply_symm_apply,map_zero]
    apply Prod.ext
    · exact (show q • (0:ZMod (p^a))=0 from smul_zero q)
    change q • ((v j:ZMod (q^b))-(v j₀:ZMod (q^b)))=0
    rw [smul_sub,nsmul_eq_mul,nsmul_eq_mul,sub_eq_zero,← Nat.cast_mul,← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (lv j j₀)
  refine ⟨⟨a,b,rfl,f.symm base,fun i => f.symm (R i),fun j => f.symm (C j),rp,cp⟩,?_⟩
  intro i j x
  change (x.val:ZMod (p^a*q^b))=f.symm base+f.symm (R i)+f.symm (C j) ↔ _
  rw [← f.injective.eq_iff,map_natCast,map_add,map_add,RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,Prod.ext_iff]
  change ((x.val:ZMod (p^a))=(u i₀:ZMod (p^a))+(u i-u i₀)+0 ∧
    (x.val:ZMod (q^b))=(v j₀:ZMod (q^b))+0+(v j-v j₀)) ↔ _
  rw [add_zero,add_zero,add_sub_cancel,add_sub_cancel,
    ZMod.natCast_eq_natCast_iff,ZMod.natCast_eq_natCast_iff]
  rfl

omit [NeZero N] in
theorem simple_line (size : n=p^a) {u : I → ℕ} (h : siblings p a u) :
    ∃ g : I → ZMod n, (∀ i j, p • (g i-g j)=0) ∧
    ∀ i, ∀ x : ZMod N, (x.val:ZMod n)=g i ↔ atNode p a (u i) x := by
  subst n
  refine ⟨fun i => (u i:ZMod (p^a)),fun i j => ?_,fun i x =>
    ZMod.natCast_eq_natCast_iff _ _ _⟩
  rw [smul_sub,nsmul_eq_mul,nsmul_eq_mul,sub_eq_zero,← Nat.cast_mul,← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h _ _)

end OrderFour.Ternary
