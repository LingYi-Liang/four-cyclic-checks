import OrderFour.LocalProjection
set_option autoImplicit false
noncomputable section
namespace OrderFour.Direct
open Finset Rect Filtering
open scoped Classical
variable {N M : ℕ} [NeZero N]
variable {A B D R W T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ} {e : Bool}

open Reduction

def reducedK (B : Finset (ZMod N)) (x z : ZMod N) :=
  ∑ w ∈ oddCols B, reduce (entry false x w) * reduce (adj false z w)

def term (B : Finset (ZMod N)) (x y z : ZMod N) :=
  reduce (entry false z y) * reducedK B x z

def projected (B D : Finset (ZMod N)) (x y : ZMod N) :=
  ∑ z ∈ D, term B x y z

def innerR (B : Finset (ZMod N)) (e : Bool) (x z : ZMod N) : ↥coeffs :=
  ∑ w ∈ oddCols B, entry e x w * adj e z w

def actR (B D : Finset (ZMod N)) (e : Bool) (x y : ZMod N) : ↥coeffs :=
  ∑ z ∈ D, entry e z y * innerR B e x z

theorem red_inner (B : Finset (ZMod N)) (e : Bool) (x z : ZMod N) :
    reduce (innerR B e x z) = reducedK B x z := by
  cases e <;> simp only [innerR,reducedK,map_sum,map_mul,entry_same,adj_same]

theorem red_act (B D : Finset (ZMod N)) (e : Bool) (x y : ZMod N) :
    reduce (actR B D e x y) = projected B D x y := by
  cases e <;> simp only [actR,projected,term,map_sum,map_mul,red_inner,entry_same]

theorem cast_inner (B : Finset (ZMod N)) (e : Bool) (x z : ZMod N) :
    coeffs.subtype (innerR B e x z) =
    ∑ w ∈ oddCols B, twisted (shearPhase e) x w * star (twisted (shearPhase e) z w) := by
  simp only [innerR,map_sum,map_mul]
  rfl

theorem cast_act (B D : Finset (ZMod N)) (e : Bool) (x y : ZMod N) :
    coeffs.subtype (actR B D e x y) = act (twisted (shearPhase e)) (oddCols B) D x y := by
  rw [transpose_act]
  simp only [actR,map_sum,map_mul,cast_inner]
  rfl

theorem low_support (eq : N=4*M) (sp : Spectral A B)
    {x z} (hx : x ∈ A) (hz : z ∈ A) (d : bit x ≠ bit z) : reducedK B x z = 0 := by
  have bits : lowBit x ≠ lowBit z := fun he => d (by unfold bit;rw [he])
  have id := separate eq bits
    (sp.symm.2.2 x hx z hz (fun he => d (congrArg bit he))) 1
  let c := shearPhase false (lowBit x) 1 * star (shearPhase false (lowBit z) 1)
  have h : coeffs.subtype (innerR B false x z) = 0 := by
    rw [cast_inner,← zero_mul c,← id,sum_mul]
    have filt : oddCols B = B.filter (fun w => lowBit w=1) := by
      ext w
      simp [oddCols,bit]
    rw [filt]
    refine sum_congr rfl fun w hw => ?_
    unfold twisted c
    rw [(mem_filter.mp hw).2,star_mul,star_char,mul_sub,sub_eq_add_neg,
      AddChar.map_add_eq_mul,mul_comm x,mul_comm z]
    ring
  have hz' : innerR B false x z=0 := Subtype.ext h
  rw [← red_inner B false,hz',map_zero]

theorem local_sum (eq : N=4*M) (sp : Spectral A B)
    {x} (hx : x ∈ A) (y : ZMod N) (sub : D ⊆ A) (le : R ⊆ D)
    (same : ∀ z ∈ D, bit x=bit z → (z ∈ R ↔ Selections.highBit z=true)) :
    projected B R x y = projected B (D.filter fun z => Selections.highBit z=true) x y := by
  have trim (S : Finset (ZMod N)) (s : S ⊆ D) :
      projected B S x y = projected B (S.filter fun z => bit x=bit z) x y := by
    symm
    apply sum_subset (filter_subset _ _)
    intro z hz out
    have ne : bit x ≠ bit z := fun n => out (mem_filter.mpr ⟨hz,n⟩)
    rw [term,low_support eq sp hx (sub (s hz)) ne,mul_zero]
  rw [trim R le,trim _ (filter_subset _ _)]
  congr 1
  ext z
  simp only [mem_filter]
  exact ⟨fun h => ⟨⟨le h.1,(same z (le h.1) h.2).mp h.1⟩,h.2⟩,
    fun h => ⟨(same z h.1.1 h.2).mpr h.1.2,h.2⟩⟩

omit [NeZero N] in
theorem odd_one {m : ℕ} (h : Odd m) : (m:Residue)=1 := by
  obtain ⟨a,rfl⟩ := h
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,two_zero,zero_mul,zero_add]

theorem local_mask (eq : N=4*M) (sp : Spectral A B)
    (hr : Saturated A B (twisted (shearPhase e)) R W)
    (ht : Saturated A B (twisted (shearPhase e)) D (oddCols W)) (sub : R ⊆ D)
    (sign : ∀ y ∈ W, ∀ u ∈ W, UpToSign (twisted (shearPhase e)) D y u)
    (vol : Odd (R.card * (oddCols W).card))
    {x y} (hx : x ∈ A) (hy : y ∈ W) :
    projected B R x y = if x ∈ D then reduce (entry false x y) else 0 := by
  obtain ⟨ε,pm,val⟩ := act_value (Pairing.signed sp eq e) hr ht sub rfl sign hx hy
  rw [← red_act B R e]
  have same : reduce (entry e x y) = reduce (entry false x y) := by
    cases e with
    | false => rfl
    | true => exact entry_same _ _
  by_cases hit : x ∈ D
  · rw [if_pos hit] at val ⊢
    let n := R.card*(oddCols W).card
    rcases pm with pos|neg'
    · have a : actR B R e x y = (n:↥coeffs)*entry e x y := by
        apply coeffs.subtype_injective
        rw [cast_act,val,pos,one_mul,map_mul,map_natCast]
        rfl
      rw [a,map_mul,map_natCast,odd_one vol,one_mul,same]
    · have a : actR B R e x y = -((n:↥coeffs)*entry e x y) := by
        apply coeffs.subtype_injective
        rw [cast_act,val,neg',neg_one_mul,neg_mul,map_neg,map_mul,map_natCast]
        rfl
      rw [a,map_neg,map_mul,map_natCast,odd_one vol,one_mul,Reduction.neg,same]
  · rw [if_neg hit] at val ⊢
    have a : actR B R e x y=0 := Subtype.ext ((cast_act B R e x y).trans val)
    rw [a,map_zero]

end OrderFour.Direct
