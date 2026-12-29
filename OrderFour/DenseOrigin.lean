import OrderFour.ReturnParity
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}

variable [NeZero q] {u v c d : ℕ}
variable (g : Layout q a b u v c d eq A B D)
variable {i j : Fin 3} {l : Fin 4} {t : Fin q}
include g

theorem Layout.odd_zero (m : atNode 3 (c+1) z.val y)
    (n : atNode q (d+1) z.val y) (hx : x ∈ D) : horiz M (x*(y-z))=0 := by
  have q0 := g.primes.pq
  have e : M=3^a*q^b := by have := g.size;omega
  have dp : 3^a ∣ N := by rw [g.size];exact dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _
  have dq : q^b ∣ N := by rw [g.size];exact dvd_mul_of_dvd_right (Nat.dvd_mul_left _ _) _
  have sa := g.split3
  have sb := g.splitQ
  have left : Same 3 u x 0 := (node_iff ((pow_dvd_pow _ (by omega : u≤a)).trans dp)).mp
    (by rw [ZMod.val_zero];exact (g.row hx).1)
  have right : Same q v x 0 := (node_iff ((pow_dvd_pow _ (by omega : v≤b)).trans dq)).mp
    (by rw [ZMod.val_zero];exact (g.row hx).2)
  rw [Same,sub_zero] at left right
  apply horiz_cancel eq g.odd
  rw [e,Nat.cast_mul]
  apply ((q0.pow a b).cast (R:=ZMod N)).mul_dvd
  · have l := (node_iff ((pow_dvd_pow _ (by omega : c+1≤a)).trans dp)).mp m
    rw [Nat.cast_pow,show a=u+(c+1) by omega,pow_add]
    exact mul_dvd_mul left l
  have u' := (node_iff ((pow_dvd_pow _ (by omega : d+1≤b)).trans dq)).mp n
  rw [Nat.cast_pow,show b=v+(d+1) by omega,pow_add]
  exact mul_dvd_mul right u'

theorem Layout.tally :
    population eq D (0:ZMod 1)=(fun k => ∑ j, cellCounts (six eq D q u v 0) j k) := by
  funext k
  simp_rw [← g.cards]
  rw [byColour_left]
  unfold population byColour
  congr 2
  ext x
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro hx
  rw [markedBox,and_iff_right (g.row hx),and_iff_right (Subsingleton.elim _ _)]

theorem Layout.collapse (m : atNode 3 (c+1) z.val y)
    (n : atNode q (d+1) z.val y) (zero : mask D (y-z)=0) :
    combine (colour eq (y-z)) false (population eq D (0:ZMod 1))=0 := by
  rw [← tally_signed]
  have rel := fourth_zero eq g.odd zero false
  have term (x) (hx : x ∈ D) : ZMod.stdAddChar (horiz M (y-z))^x.val=1 := by
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,horiz_mul,
      g.odd_zero m n hx,AddChar.map_zero_eq_one]
  have total : (∑ x ∈ D, (mark eq false (y-z) x:ℂ))=0 := by
    refine Eq.trans (sum_congr rfl ?_) rel
    intro x hx
    rw [term x hx,mul_one]
  unfold signed
  rw [filter_true_of_mem (fun _ _ => Subsingleton.elim _ _)]
  exact_mod_cast total

omit g [NeZero q] [NeZero N] in
theorem impossible_binary (d l : ℤ) (pd : 0<d) (pl : 0<l) (k : ZMod 4) :
    combine k false (fun i => ∑ j, cellCounts ⟨d+l,d,d,l,l,l⟩ j i)≠0 := by
  let C := fun i => ∑ j, cellCounts ⟨d+l,d,d,l,l,l⟩ j i
  have m : C 0=d+l+d+d := by simp [C,Fin.sum_univ_three,cellCounts]
  have n : C 1=l := by simp [C,Fin.sum_univ_three,cellCounts]
  have u : C 2=l := by simp [C,Fin.sum_univ_three,cellCounts]
  have v : C 3=l := by simp [C,Fin.sum_univ_three,cellCounts]
  obtain ⟨a,_,b,c,_,e⟩ := component_vectors C
  change combine k false C≠0
  rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 from by revert k;decide with h|h|h|h <;> rw [h] <;> omega

theorem Layout.initial_packet {m l : ℤ} (pd : 0<m) (pl : 0<l)
    (cnt : six eq D q u v 0=⟨m+l,m,m,l,l,l⟩) (hy : y ∈ B)
    (loc : boxAt q (c+1) (d+1) (child 3 c 0 (g.tag i)) 0 y) :
    y ∈ g.packet i := by
  by_contra no
  obtain ⟨z,hz⟩ := (g.sat i).nt
  have p := (g.anchors i z hz).1
  have van := g.collapse (loc.1.same p.1) (loc.2.same p.2)
    (anchor_zero g.sp (g.sat i) hy hz no)
  rw [g.tally,cnt] at van
  exact impossible_binary _ _ pd pl _ van

end OrderFour.Ternary
