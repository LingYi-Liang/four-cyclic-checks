import OrderFour.ThreeLabels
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


open Changes
variable (g : OppositeBlocks t i) (red : t.Reduced) (pr : Primes p q)

structure Extra (g : OppositeBlocks t i) (s : Fin q) (n : ι) (x y : ZMod N) : Prop where
  off : g.H 0 s=0
  used : sameGroup t.dep j k D n
  key : t.key n=location t i 0 s
  hx : x ∈ inBlock t i g.x
  hy : y ∈ P n
  outside : y ∉ P i
  adj : g.x ∈ P n
  size : (P n).card=(P i).card
  left : digitsOf π x j.rev.val ≠ digitsOf π y j.rev.val
  right : digitsOf ρ x k.rev.val ≠ digitsOf ρ y k.rev.val

include g red pr in
theorem OppositeBlocks.extra : ∃ s n x y, Extra g s n x y := by
  have hp := pr.odd
  have hq := pr.odd.trans pr.lt
  obtain ⟨a,s,l,r⟩ := g.off_exists
  have c := g.off red l r
  obtain ⟨m,n,_,gn,_,on,mx,eq,sz⟩ := g.middle red pr l r
  have ne := c.missQ n gn on
  have big : ∃ y ∈ P n, y ∉ P i := by
    by_contra! sub
    exact ne (eq_of_subset_of_card_le (fun _ h => sub _ h) (by rw [← eq,sz]))
  obtain ⟨y,hy,no⟩ := big
  obtain ⟨x,hx,p,q⟩ := outside g.data.hx (g.rich c hp hq).1 hp hq y
  exact ⟨s,n,x,y,r,gn,on,hx,hy,no,eq ▸ mx,eq ▸ sz,p,q⟩

variable {g} (aux : Extra g s n x y)
include aux

theorem Extra.first : x ∈ P i := (mem_filter.mp aux.hx).1

theorem Extra.second : x ∈ P n := by
  apply (t.saturated_colour aux.used (g.data.group.2.2 aux.first)).mpr
  rw [(mem_filter.mp aux.hx).2]
  exact mem_image_of_mem _ aux.adj

theorem Extra.colours : colour t.eq g.x≠colour t.eq y ∧ colour t.eq g.z≠colour t.eq y := by
  have outside : colour t.eq y ∉ palette t.eq (P i) :=
    fun h => aux.outside ((t.saturated_colour g.data.group (aux.used.2.2 aux.hy)).mpr h)
  exact ⟨fun h => outside (h ▸ mem_image_of_mem _ g.data.hx),
    fun h => outside (h ▸ mem_image_of_mem _ g.data.hz)⟩

include red

theorem Extra.absent {b : Fin q} (nz : g.H u b ≠ 0) :
    panel t i x y u b=0 := by
  obtain ⟨m,gm,key,pm⟩ := g.at_label red nz
  change t.coeff x y (location t i u b)=0
  rw [← key,t.single red (g.data.group.2.2 aux.first) aux.left aux.right gm
    (show x ∈ P m by rw [pm];exact aux.first),Rect.weight,pm,if_neg (fun h => aux.outside h.2)]

theorem Extra.opposite (l : g.H u 0=0) :
    panel t i x y u 0= - panel t i x y 0 s := by
  have law : Additive (panel t i x y) :=
    t.additive (g.data.group.2.2 aux.first) (aux.used.2.2 aux.hy) aux.left aux.right (t.key i)
  have eq := law u 0 s 0
  rw [aux.absent red (g.base red),aux.absent red (matching_corner g.diag (g.base red) l aux.off)] at eq
  omega

include pr in
theorem Extra.same_set (l : g.H u 0=0) :
    ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u 0 ∧ P m=P n := by
  obtain ⟨m,n',gm,gn,om,on,mx,eq,_⟩ := g.middle red pr l aux.off
  have same := t.separate red gn aux.used (on.trans aux.key.symm)
    (show g.x ∈ P n' by rw [← eq];exact mx) aux.adj
  exact ⟨m,gm,om,eq.trans (congrArg P same)⟩

end OrderFour.Advance
