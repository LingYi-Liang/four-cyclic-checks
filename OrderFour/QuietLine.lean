import OrderFour.CompareBands
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}


variable (t : Interior M A B D e P Q f π ρ j k)





variable {t} (v : Quiet t i x z y) (red : t.Reduced)

variable [Fintype ι]

include v red in
theorem Quiet.occupation (hp : 2<p) (hq : 2<q) :
    (∀ u, vTable t i x z u 0=smallWeight t i x) ∨
    ∀ s, vTable t i x z 0 s=smallWeight t i x := by
  have vals (u s) : vTable t i x z u s=0 ∨ vTable t i x z u s=smallWeight t i x ∨
      vTable t i x z u s=B.card := by
    rcases v.data red u s with a|⟨_,_,_,mx⟩
    · exact Or.inl a
    · exact Or.inr (mx.imp And.right And.right)
  rcases crossing _ v.additive v.size.1 v.size.2 vals 0 0 (v.base red) with a|b|⟨u,s,nu,ns,low,h⟩
  · exact Or.inl a
  · exact Or.inr b
  rcases h with h|h
  · exact (v.no_two_uniform hp hq (v.mixP red nu.symm (v.base red) h) (v.mixQ red ns low h)).elim
  · exact (v.no_two_uniform hp hq (v.mixP red nu low h) (v.mixQ red ns.symm (v.base red) h)).elim

def contrast (M : ℕ) (e : Bool) (x y r : ZMod N) :=
  colourSign M e x r * colourSign M e y r

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem compare_sign (u w : ZMod N) :
    contrast M e x y u=contrast M e x y w ↔
    colourSign M e x u*colourSign M e x w=colourSign M e y u*colourSign M e y w := by
  unfold contrast
  have alg (a b c d : ℤ) (ha : a*a=1) (hd : d*d=1) : a*b=c*d ↔ a*c=b*d := by
    constructor
    · intro h
      calc
        _ = a*(c*d)*d := by rw [mul_assoc a, mul_assoc c,hd,mul_one]
        _ = _ := by rw [← h,← mul_assoc a,ha,one_mul]
    · intro h
      calc
        _ = a*(b*d)*d := by rw [mul_assoc a, mul_assoc b,hd,mul_one]
        _ = _ := by rw [← h,← mul_assoc a,ha,one_mul]
  exact alg _ _ _ _ (sign_square _ _ _ _) (sign_square _ _ _ _)

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem rigid_on (modulus : N=4*M)
    (hx : x ∈ D) (hz : z ∈ D) (hy : y ∈ D)
    (different : colour modulus x≠colour modulus y)
    (covers : ∀ i ∈ D, colour modulus i=colour modulus x ∨ colour modulus i=colour modulus y) {s d : ℕ} (big : 2<s)
    (α : ZMod N → Fin s) (β : ZMod N → Fin d) (βdiff : β x≠β z)
    (no : ∀ a ∈ (patch modulus D (colour modulus x)), ∀ b ∈ D \ (patch modulus D (colour modulus x)), α a≠α b → β a=β b)
    (r : Fin s → ZMod N)
    (comp : ∀ a b, a≠b → EqualCounts D α
      (fun u => colourSign M e u (r a)*colourSign M e u (r b))) :
    ∀ l m, contrast M e x y (r l)=contrast M e x y (r m) := by
  have missing : y ∈ D \ patch modulus D (colour modulus x) :=
    mem_sdiff.mpr ⟨hy,fun h => different (mem_filter.mp h).2.symm⟩
  have other {a : ZMod N} (h : a ∈ D \ patch modulus D (colour modulus x)) :
      colour modulus a=colour modulus y :=
    (covers _ (mem_sdiff.mp h).1).resolve_left fun e =>
      (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,e⟩)
  let F b := contrast M e x y (r b)
  have possibilities (b) : F b=1 ∨ F b= -1 := by
    unfold F contrast colourSign;split_ifs <;> norm_num
  obtain ⟨a,b,ne,same⟩ := repeat_bool big (fun i => decide (F i=1))
  have eq : F a=F b := by
    have := decide_eq_decide.mp same
    rcases possibilities a with a|a <;> rcases possibilities b with b|b <;> omega
  have balance : Balanced D α := by
    apply equal_plain (comp a b ne) (sign_nonzero e M x (r a) (r b))
    intro i hi
    have k := (compare_sign (x:=x) (y:=y) (M:=M) (e:=e) (r a) (r b)).mp eq
    rcases covers i hi with h|h
    · rw [same_sign _ _ h,same_sign _ _ h]
    · rw [same_sign _ _ h,same_sign _ _ h,← k]
  intro l m
  by_contra diff
  have ln : l≠m := by rintro rfl;exact diff rfl
  have n : colourSign M e x (r l)*colourSign M e x (r m) ≠
      colourSign M e y (r l)*colourSign M e y (r m) := by
    exact fun h => diff ((compare_sign _ _).mpr h)
  have sub : (patch modulus D (colour modulus x)) ⊆ D := filter_subset _ _
  have un := union_sdiff_of_subset sub
  have both := classes (S:=(patch modulus D (colour modulus x))) (T:=D \ (patch modulus D (colour modulus x))) balance (comp l m ln)
    (disjoint_left.mpr (fun _ h1 h2 => (mem_sdiff.mp h2).2 h1)) un.symm n
    (fun _ ha => by rw [same_sign modulus e (mem_filter.mp ha).2,same_sign modulus e (mem_filter.mp ha).2])
    (fun _ hb => by rw [same_sign modulus e (other hb),same_sign modulus e (other hb)])
  obtain ⟨_,fixed⟩ := forced_fixed both.1 both.2 ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ ⟨y,missing⟩ big no
  rw [un] at fixed
  exact βdiff ((fixed _ hx).trans (fixed _ hz).symm)

include v
omit [Fintype ι] in
theorem Quiet.rigid {s d : ℕ} (big : 2<s)
    (α : ZMod N → Fin s) (β : ZMod N → Fin d) (βdiff : β x≠β z)
    (no : ∀ a ∈ colourClass t x, ∀ b ∈ D \ colourClass t x, α a≠α b → β a=β b)
    (r : Fin s → ZMod N)
    (comp : ∀ a b, a≠b → EqualCounts D α
      (fun u => colourSign M e u (r a)*colourSign M e u (r b))) :
    ∀ l m, contrast M e x y (r l)=contrast M e x y (r m) :=
  rigid_on t.eq v.hx v.hz v.hy v.diff v.covers big α β βdiff no r comp

end OrderFour.Advance
