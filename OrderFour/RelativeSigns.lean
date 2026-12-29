import OrderFour.ColumnDigit
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable [NeZero p] {π : ZMod N →+* ZMod (p^a)} {j : Fin a}

variable {ι : Type} [Fintype ι] {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N}
variable {i k : ι}

theorem vertical_cross (eq : N=4*M) (odd : Odd M) (e : Bool) (x z y w : ZMod N) :
    vertical M e x y * vertical M e z w = vertical M e x w * vertical M e z y ↔
    colourSign M e x y * colourSign M e z y = colourSign M e x w * colourSign M e z w := by
  rw [← cast_sign eq odd e x y,← cast_sign eq odd e z w,← cast_sign eq odd e x w,
    ← cast_sign eq odd e z y,← Int.cast_mul,← Int.cast_mul,Int.cast_inj]
  let C := colourSign (N:=N) M e
  have h (x y : ZMod N) : C x y * C x y=1 := sign_square _ _ _ _
  change C x y * C z w=C x w * C z y ↔ C x y*C z y=C x w*C z w
  have aux (u v : ZMod N) (a b : ℤ) :
      a*C z u=b*C z v → a*C z v=b*C z u := by
    intro g
    calc
      _ = (a*C z u)*(C z u*C z v) := by rw [mul_assoc,← mul_assoc (C z u),h,one_mul]
      _ = _ := by rw [g,mul_assoc,mul_comm (C z u),← mul_assoc (C z v),h,one_mul]
  exact ⟨aux w y _ _,aux y w _ _⟩

variable (t : LastTable M A B e P Q f j.val (fun x => digitsOf π x j.rev.val) D)
include t

theorem LastTable.relative (sub : P i ⊆ D) (hx : x ∈ P i) (hz : z ∈ P i)
    (ne : digitsOf π x j.rev.val ≠ digitsOf π z j.rev.val)
    (inside : ∀ k, t.group k → RankOne (vertical M e) (P k) (Q k)) (k : Fin p) :
    ∃ r, t.group r ∧ label p j.val f r=target p j.val (f i) k ∧ P r=P i ∧
      ∀ x ∈ P i, ∀ z ∈ P i, ∀ y ∈ Q r,
        colourSign M e x y*colourSign M e z y =
        colourSign M e x (f i)*colourSign M e z (f i) := by
  obtain ⟨n,h⟩ := accessible p j.val (f i) k
  obtain ⟨r,gr,eq,mem,size⟩ := t.same_support sub hx hz ne n
  refine ⟨r,gr,eq.trans h.symm,mem,?_⟩
  intro u hu v hv y hy
  have s := inside r gr
  rw [mem] at s
  have a := (vertical_cross t.eq t.odd e u v y (f r)).mp
    (s _ hu _ hv _ hy _ (t.repr r))
  exact a.trans (t.same_sign sub hx hz ne gr n eq mem size _ hu _ hv)

theorem LastTable.group_line (sub : P i ⊆ D) (hx : x ∈ P i) (hz : z ∈ P i)
    (ne : digitsOf π x j.rev.val ≠ digitsOf π z j.rev.val)
    (inside : ∀ k, t.group k → RankOne (vertical M e) (P k) (Q k))
    (uniform : ∀ k, t.group k → ∀ y ∈ Q k, addr p j.val y=label p j.val f k)
    (left : ∀ y ∈ P i, prefixOf (digitsOf π y) j.rev.val=prefixOf (digitsOf π x) j.rev.val)
    (other : ∀ y ∈ P i, ∀ w ∈ P i, Same q b y w) :
    ∃ (r : Fin p → ι) (d : Band A B D (P i) (univ.biUnion fun k => Q (r k)) M q b e π j),
      d.y0=prefixOf (digitsOf π (f i)) j.val ∧ ∀ k : Fin p, t.group (r k) ∧ P (r k)=P i ∧
        Q (r k)=Advance.part π (univ.biUnion fun k => Q (r k)) j k := by
  choose r gr key mem sign using t.relative sub hx hz ne inside
  let W := univ.biUnion fun k => Q (r k)
  have dest (k) (y) (hy : y ∈ Q (r k)) :
      prefixOf (digitsOf π y) j.val=prefixOf (digitsOf π (f i)) j.val ∧
      digitsOf π y j.val=k :=
    address π j _ _ _ ((uniform _ (gr k) y hy).trans (key k))
  have decidePart (k) : Q (r k)=Advance.part π W j k := by
    ext y
    rw [Advance.part,mem_filter]
    constructor
    · exact fun hy => ⟨mem_biUnion.mpr ⟨k,mem_univ _,hy⟩,(dest k y hy).2⟩
    rintro ⟨hY,u⟩
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp hY
    rw [((dest m y hm).2.symm.trans u)] at hm
    exact hm
  have profile (u) (hu : u ∈ P i) (v) (hv : v ∈ P i) (y) (hy : y ∈ W) :
      colourSign M e u y*colourSign M e v y =
      colourSign M e u (f i)*colourSign M e v (f i) := by
    obtain ⟨k,_,m⟩ := mem_biUnion.mp hy
    exact sign k u hu v hv y m
  refine ⟨r,⟨sub,_,prefixOf (digitsOf π (f i)) j.val,left,?_,?_,?_,?_⟩,rfl,fun k => ⟨gr k,mem k,decidePart k⟩⟩
  · intro y hy
    obtain ⟨k,_,m⟩ := mem_biUnion.mp hy
    exact (dest k y m).1
  · intro u hu v hv _ _ _ _
    exact dvd_mul_of_dvd_left (other _ hu _ hv) _
  · intro k
    rw [← decidePart,← mem k];exact t.part.sat _
  · intro u hu v hv y hy w hw
    exact (vertical_cross t.eq t.odd e u v y w).mpr
      ((profile u hu v hv y hy).trans (profile u hu v hv w hw).symm)

end OrderFour.Advance
