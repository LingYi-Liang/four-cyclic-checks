import OrderFour.OpenCorner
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




variable {v : Fin p} {w' : Fin q} {g : ManyColours t i}


variable (a0 : OpenCorner g m u v s w')
include a0

theorem OpenCorner.total (pair : Joint t x z) (same : colour t.eq x=colour t.eq z) :
    t.coeff x z (location t i u s) + t.coeff x z (location t i v w')=2*((Q i).card:ℤ) := by
  obtain ⟨l,gl,hl,el⟩ := g.point v s a0.across
  obtain ⟨r,gr,hr,er⟩ := g.point u w' a0.along
  have law : Additive (panel t i x z) := t.additive pair.hx pair.hz pair.left pair.right _
  have val (a : ZMod N) : contrast M e x z a=1 := by
    rw [contrast,same_sign t.eq e same,sign_square]
  have h : t.coeff x z (location t i u s) + t.coeff x z (location t i v w') =
      t.coeff x z (location t i u w') + t.coeff x z (location t i v s) := law u v s w'
  rw [h,g.full_value pair gr hr er,g.full_value pair gl hl el,val,val,mul_one,two_mul]

theorem OpenCorner.half : D.card=2*(P m).card := by
  obtain ⟨a,ha,b,hb,pair,same⟩ := a0.witness
  have large := g.width a0.group a0.sm
  have h := a0.total pair same
  rw [← a0.key,t.single g.reduced pair.hx pair.left pair.right a0.group ha,
    same_weight t ha hb same] at h
  have pos : 0≤t.coeff a b (location t i v w') := by
    apply sum_nonneg
    intro n _
    rw [Rect.weight,same_sign t.eq e same,sign_square,mul_one]
    split <;> omega
  apply g.half a0.group
  by_cases z : t.coeff a b (location t i v w')=0
  · omega
  obtain ⟨n,_,_,_,_,_,eq,big⟩ := g.off_value pair a0.far_empty z
  rw [abs_of_nonneg pos] at eq
  omega

omit [Fintype ι] in
theorem OpenCorner.neighbours (y : ZMod N) (hy : y ∈ Q m) :
    NeighbourAt p q (a-t.dep.l m-1) (b-t.dep.r m) P Q D y ∧
    NeighbourAt p q (a-t.dep.l m) (b-t.dep.r m-1) P Q D y := by
  obtain ⟨l,gl,hl,el⟩ := g.point v s a0.across
  obtain ⟨r,gr,hr,er⟩ := g.point u w' a0.along
  have ey := (t.address a0.group hy).trans a0.key
  have p0 := t.near_p (Subset.refl D) (y:=f l) (w:=y) el ey a0.ne_p
  have q0 := t.near_q (Subset.refl D) (y:=f r) (w:=y) er ey a0.ne_q
  rw [a0.group.1,a0.group.2.1,show a-j.rev.val=j.val+1 by rw [Fin.val_rev];omega,
    show b-k.rev.val=k.val+1 by rw [Fin.val_rev];omega,Nat.add_sub_cancel,Nat.add_sub_cancel]
  exact ⟨⟨l,hl,_,t.repr l,p0.left.symm,p0.right.symm⟩,
    ⟨r,hr,_,t.repr r,q0.right.symm,q0.left.symm⟩⟩

theorem OpenCorner.recover (pr : Primes p q)
    (extra : Saturated A B (twisted (shearPhase e)) (D \ P m) (Q m)) :
    (∃ n, P n=D \ P m ∧ Q n=Q m) ∧ ∃ r s, Changes.Switch M A B e D (Q m) r s ∧
      Changes.half D r false=P m ∧ Changes.half D r true=D \ P m := by
  have ann := fun a ha b hb y hy w hw => t.divisor a0.group (x:=a) (z:=b) (y:=y) (w:=w)
    ha hb hy hw
  have inc := a0.group.2.2
  have odd : (D \ P m).card%2=1 := by
    have o := (t.proper a0.group a0.sm).1
    have h := a0.half
    rw [card_sdiff_of_subset inc];omega
  refine ⟨?_,reverse_split t.sp t.eq t.odd inc (t.partition.sat m) extra ann⟩
  apply two_neighbours (t.eq.trans (congrArg (4*·) t.size)) pr t.sp t.partition t.dep m
    _ _ inc extra odd
  · exact fun y hy => (a0.neighbours y hy).1
  · exact fun y hy => (a0.neighbours y hy).2
  · rw [a0.group.1,a0.group.2.1];exact t.level
  · rw [a0.group.1,a0.group.2.1];exact t.whole

theorem OpenCorner.mixed (pr : Primes p q) (mix : mixedColours t m) :
    (∃ n, P n=D \ P m ∧ Q n=Q m) ∧ ∃ r s, Changes.Switch M A B e D (Q m) r s ∧
      Changes.half D r false=P m ∧ Changes.half D r true=D \ P m := by
  apply a0.recover pr
  exact (two_direction_recovery t.eq t.odd t.sp (t.partition.sat m) t.sub
    a0.group.2.2 a0.half mix (fun _ hx _ hz _ hy _ hw => t.divisor a0.group hx hz hy hw)).1

end OrderFour.Advance
