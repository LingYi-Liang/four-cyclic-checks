import OrderFour.TernaryObstruction
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}


def slide (w : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x-w,fun _ _ e => sub_left_inj.mp e⟩

def relocate (A : Finset (ZMod N)) (w : ZMod N) := A.map (slide w)

omit [NeZero N] in
theorem in_slide (x w : ZMod N) : x-w ∈ relocate A w ↔ x ∈ A :=
  mem_map' (slide w)

omit [NeZero N] in
theorem unpack (m : x ∈ relocate A w) : ∃ y ∈ A, y-w=x := mem_map.mp m

omit [NeZero N] in
theorem relocate_card (A : Finset (ZMod N)) (w : ZMod N) :
    (relocate A w).card=A.card := card_map _

omit [NeZero N] in
theorem relocate_nonempty (h : A.Nonempty) (w : ZMod N) : (relocate A w).Nonempty :=
  h.map

theorem shifted_spectrum (sp : Spectral A B) (r s : ZMod N) :
    Spectral (relocate A r) (relocate B s) := by
  refine ⟨relocate_nonempty sp.1 _,by rw [relocate_card,relocate_card,sp.2.1],?_⟩
  intro u hu v hv ne
  obtain ⟨x,hx,rfl⟩ := unpack hu
  obtain ⟨y,hy,rfl⟩ := unpack hv
  have d : x≠y := fun e => ne (by rw [e])
  rw [sub_sub_sub_cancel_right,relocate,sum_map]
  change ∑ a ∈ A, ZMod.stdAddChar ((a-r)*(x-y))=0
  simp_rw [sub_mul,sub_eq_add_neg _ (r*(x-y)),AddChar.map_add_eq_mul]
  rw [← sum_mul,sp.2.2 x hx y hy d,zero_mul]

theorem shifted_saturation
    (sat : Saturated A B (fun x y => ZMod.stdAddChar (x*y)) D V) (r s : ZMod N) :
    Saturated (relocate A r) (relocate B s) (fun x y => ZMod.stdAddChar (x*y))
      (relocate D r) (relocate V s) := by
  refine ⟨map_subset_map.mpr sat.rows,map_subset_map.mpr sat.cols,relocate_nonempty sat.nr _,
    relocate_nonempty sat.nt _,?_,by simp only [relocate_card,sat.size]⟩
  intro x hx y hy z hz w hw
  obtain ⟨u,hu,rfl⟩ := unpack hx
  obtain ⟨v,hv,rfl⟩ := unpack hy
  obtain ⟨l,hl,rfl⟩ := unpack hz
  obtain ⟨m,hm,rfl⟩ := unpack hw
  have cross := sat.rank _ hu _ hv _ hl _ hm
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul] at cross ⊢
  rw [show (u-r)*(l-s)+(v-r)*(m-s)=(u*l+v*m)+((2*r-u-v)*s-r*(l+m)) by ring,
    show (u-r)*(m-s)+(v-r)*(l-s)=(u*m+v*l)+((2*r-u-v)*s-r*(l+m)) by ring,
    AddChar.map_add_eq_mul,cross,AddChar.map_add_eq_mul _ (u*m+v*l)]

omit [NeZero N] in
theorem same_slides (w : ZMod N) : Same p r (x-w) (z-w) ↔ Same p r x z := by
  rw [Same,Same,sub_sub_sub_cancel_right]

theorem slide_node (div : p^r ∣ N) :
    atNode p r 0 (x-w) ↔ Same p r x w := by
  rw [← ZMod.val_zero (n:=N),node_iff div,Same,sub_zero]
  rfl

theorem slide_letter [NeZero p] (div : p^(r+1) ∣ N) (h : Same p r x z) (w : ZMod N) :
    letter p r (x-w)=letter p r (z-w) ↔ letter p r x=letter p r z := by
  have d := (pow_dvd_pow p (Nat.le_succ r)).trans div
  have a := (node_iff d).mpr h
  have b := (node_iff d).mpr ((same_slides w).mpr h)
  have t := (node_iff (x:=x-w) (z:=z-w) div).trans (same_slides w)
  rw [same_letter,and_iff_right b,← node_iff div,same_letter,and_iff_right a] at t
  exact t

theorem set_colour (eq : N=4*M) (odd : Odd M) (z : ZMod N) (k : ZMod 4)
    (d : p^a ∣ M) (u : q^b ∣ M) :
    ∃ w, colour eq w=k ∧ Same p a z w ∧ Same q b z w := by
  let t : ZMod N := (k-colour eq z).val
  let w := z+M^2 • t
  have dv : (M:ZMod N) ∣ z-w := by
    unfold w
    rw [sub_add_cancel_left,nsmul_eq_mul,Nat.cast_pow]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _)
  refine ⟨w,?_,?_,?_⟩
  · unfold w t
    rw [map_add,project_colour eq odd,map_natCast,ZMod.natCast_zmod_val,add_sub_cancel]
  · rw [Same,← Nat.cast_pow];exact (Nat.cast_dvd_cast d).trans dv
  rw [Same,← Nat.cast_pow];exact (Nat.cast_dvd_cast u).trans dv

end OrderFour.Ternary
