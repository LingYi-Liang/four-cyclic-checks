import OrderFour.CornerSupport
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






variable {t}

variable [Fintype ι] {u : Fin p} {s : Fin q} (c : Corners t i u s)


variable {l n : ι} (hp : 2<p) (hq : 2<q)
include c

omit [Fintype ι] in
theorem Corners.colour_sub (gm : sameGroup t.dep j k D m)
    (mx : x ∈ P m) : inBlock t i x ⊆ P m := by
  intro y hy
  obtain ⟨my,eq⟩ := mem_filter.mp hy
  apply (t.saturated_colour gm (c.group.2.2 my)).mpr
  rw [eq]
  exact mem_image_of_mem _ mx

include hp hq in
theorem Corners.same_off (gl : sameGroup t.dep j k D l) (gn : sameGroup t.dep j k D n)
    (ol : t.key l=location t i u 0) (on : t.key n=location t i 0 s)
    (hx : x ∈ P i) (hz : z ∈ P i) (diff : colour t.eq x≠colour t.eq z)
    (lx : x ∈ P l) (nx : x ∈ P n) (rich : Rich t i x) : P l=P n := by
  obtain ⟨m,gm,far,pm⟩ := c.far
  have a := (proper_parts c.group gl c.proper (c.none l gl u 0 ol)
    (c.missP l gl ol).symm hx hz diff lx).1
  have b := (proper_parts c.group gn c.proper (c.none n gn 0 s on)
    (c.missQ n gn on).symm hx hz diff nx).1
  ext w
  by_cases dw : w ∈ P i
  · have e : w ∈ P i ∩ P l ↔ w ∈ P i ∩ P n := by rw [a,b]
    simpa only [mem_inter,dw,true_and] using e
  obtain ⟨y,hy,le,re⟩ := outside hx rich hp hq w
  have sy := (mem_filter.mp hy).1
  have ly := c.colour_sub gl lx hy
  have ny := c.colour_sub gn nx hy
  have dy := c.group.2.2 sy
  by_cases wD : w ∈ D
  case neg => exact iff_of_false (fun m => wD (gl.2.2 m)) (fun m => wD (gn.2.2 m))
  have law : Additive (panel t i y w) := t.additive dy wD le re _
  have origin : panel t i y w 0 0=0 := by
    simp only [panel,orbit,Fin.val_zero,zero_smul,add_zero]
    rw [t.single c.red dy le re c.group sy,Rect.weight,if_neg (fun h => dw h.2)]
  have end0 : panel t i y w u s=0 := by
    change t.coeff y w (location t i u s)=0
    rw [← far,t.single c.red dy le re gm (show y ∈ P m by rw [pm];exact sy),
      Rect.weight,pm,if_neg (fun h => dw h.2)]
  have active (a) (ga : sameGroup t.dep j k D a) (ay : y ∈ P a) :
      w ∈ P a ↔ t.coeff y w (t.key a)≠0 := by
    rw [t.single c.red dy le re ga ay]
    constructor
    · intro aw zero
      have val := weight_abs (Q:=Q) M e f ay aw
      rw [zero,abs_zero] at val
      have := card_pos.mpr (t.partition.sat a).nt
      omega
    · intro ne
      by_contra no
      exact ne (if_neg (fun h => no h.2))
  rw [active l gl ly,active n gn ny,ol,on]
  change panel t i y w u 0 ≠ 0 ↔ panel t i y w 0 s ≠ 0
  have root := law u 0 s 0
  omega

include hp hq in
theorem Corners.equal_size (hx : x ∈ P i) (hz : z ∈ P i)
    (diff : colour t.eq x≠colour t.eq z) (rich : Rich t i x) :
    ∃ l n, sameGroup t.dep j k D l ∧ sameGroup t.dep j k D n ∧
      t.key l=location t i u 0 ∧ t.key n=location t i 0 s ∧
      x ∈ P l ∧ P l=P n ∧ (P l).card=(P i).card := by
  have varied : Varied t i x := by
    obtain ⟨y,hy,a,b⟩ := outside hx rich hp hq x
    exact ⟨y,hy,x,mem_filter.mpr ⟨hx,rfl⟩,a,b⟩
  obtain ⟨l,n,gl,gn,ol,on,lx,nx,size⟩ := c.supplied hx varied
  have both := c.same_off hp hq gl gn ol on hx hz diff lx nx rich
  have m := (t.partition.sat l).size.trans (t.partition.sat n).size.symm
  rw [← both] at m
  have eq := Nat.mul_left_cancel (card_pos.mpr (t.partition.sat l).nr) m
  have val := (t.partition.sat l).size.trans (t.partition.sat i).size.symm
  rw [show (Q l).card=(Q i).card by omega] at val
  exact ⟨l,n,gl,gn,ol,on,lx,both,Nat.mul_right_cancel (card_pos.mpr (t.partition.sat i).nt) val⟩

end OrderFour.Advance
