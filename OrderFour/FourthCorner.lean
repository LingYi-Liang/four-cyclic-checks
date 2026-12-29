import OrderFour.AvailableNeighbour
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

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem Exchange.supply {L : ZMod (index p q j k)} (b : Exchange t L)
    (gi : sameGroup t.dep j k D i) (d f' : ℕ) (y : ZMod N)
    (close : ∀ z : ZMod N, (z.val:ZMod (index p q j k))=L → Same p d y z ∧ Same q f' y z) :
    AvailableNeighbour p q d f' A B D (twisted (shearPhase e)) P Q t.dep i y := by
  obtain ⟨l,n,gl,gn,ol,_,col,r,s,gate,hl,hn⟩ := b
  let V := half (Q l) s false
  have sub : V ⊆ Q l := filter_subset _ _
  obtain ⟨v,hv⟩ := (gate.cols false).nt
  have found := close v ((t.address gl (sub hv)).trans ol)
  intro x hx
  have un : D=P l ∪ P n := by
    rw [← hl,← hn];exact halves_union (by decide)
  rw [un,mem_union] at hx
  rcases hx with xl|xn
  · exact ⟨l,xl,gl.1.trans gi.1.symm,gl.2.1.trans gi.2.1.symm,V,sub,gate.cols false,v,hv,found⟩
  · exact ⟨n,xn,gn.1.trans gi.1.symm,gn.2.1.trans gi.2.1.symm,V,
      sub.trans (subset_of_eq col),gate.cols false,v,hv,found⟩

include c in
omit [Fintype ι] in
theorem Corners.available_p (g : Exchange t (location t i u 0))
    (y : ZMod N) (hy : y ∈ Q i) :
    AvailableNeighbour p q (a-t.dep.l i-1) (b-t.dep.r i) A B D
      (twisted (shearPhase e)) P Q t.dep i y := by
  apply g.supply c.group
  intro z hz
  have start : (y.val:ZMod (index p q j k))=location t i 0 0 := by
    simpa only [location,Fin.val_zero,zero_smul,add_zero] using t.address c.group hy
  have adj := t.near_p (Subset.refl D) hz start c.left
  rw [c.group.1,c.group.2.1,show a-j.rev.val-1=j.val by rw [Fin.val_rev];omega,
    show b-k.rev.val=k.val+1 by rw [Fin.val_rev];omega]
  exact ⟨adj.left.symm,adj.right.symm⟩

include c in
omit [Fintype ι] in
theorem Corners.available_q (g : Exchange t (location t i 0 s))
    (y : ZMod N) (hy : y ∈ Q i) :
    AvailableNeighbour p q (a-t.dep.l i) (b-t.dep.r i-1) A B D
      (twisted (shearPhase e)) P Q t.dep i y := by
  apply g.supply c.group
  intro z hz
  have start : (y.val:ZMod (index p q j k))=location t i 0 0 := by
    simpa only [location,Fin.val_zero,zero_smul,add_zero] using t.address c.group hy
  have adj := t.near_q (Subset.refl D) hz start c.right
  rw [c.group.1,c.group.2.1,show a-j.rev.val=j.val+1 by rw [Fin.val_rev];omega,
    show b-k.rev.val-1=k.val by rw [Fin.val_rev];omega]
  exact ⟨adj.right.symm,adj.left.symm⟩

theorem OppositeBlocks.partner (g : OppositeBlocks t i) (red : t.Reduced) (pr : Primes p q) :
    D.card=2*(P i).card ∧
    (∃ m, sameGroup t.dep j k D m ∧ P m=D \ P i ∧ Q m=Q i) ∧
    ∃ r s, Switch M A B e D (Q i) r s ∧ half D r false=P i ∧ half D r true=D \ P i := by
  obtain ⟨u,s,c⟩ := g.corners red
  obtain ⟨size,lp,lq⟩ := c.exchange pr.odd (pr.odd.trans pr.lt) g
  have inc := c.group.2.2
  have ann := fun a ha b hb y hy w hw => t.divisor c.group (x:=a) (z:=b) (y:=y) (w:=w)
    ha hb hy hw
  have sat := t.partition.sat i
  have col : ∃ x ∈ P i, ∃ z ∈ P i, colour t.eq x≠colour t.eq z :=
    ⟨_,g.data.hx,_,g.data.hz,g.diff⟩
  have pair := (two_direction_recovery t.eq t.odd t.sp sat t.sub inc size col ann).1
  refine ⟨size,?_,reverse_split t.sp t.eq t.odd inc sat pair ann⟩
  have odd : (D \ P i).card%2=1 := by
    have k := (t.proper c.group g.proper).1
    rw [card_sdiff_of_subset inc];omega
  obtain ⟨n,pn,qn⟩ := available_neighbours (t.eq.trans (congrArg (4*·) t.size)) pr t.sp
    t.partition t.dep i (by rw [c.group.1,c.group.2.1];exact t.level)
    (by rw [c.group.1,c.group.2.1];exact t.whole) pair odd (c.available_p lp) (c.available_q lq)
  have sub : P n ⊆ D := by rw [pn];exact sdiff_subset
  have away {l r : ℕ} (h : ∀ y ∈ Q i, AvailableNeighbour p q l r A B D
      (twisted (shearPhase e)) P Q t.dep i y)
      (bad : j.rev.val<t.dep.l n ∨ k.rev.val<t.dep.r n) :
      ∃ y ∈ Q n, ∃ w ∈ B, w ∉ Q n ∧ Same p l y w ∧ Same q r y w := by
    obtain ⟨x,hx⟩ := (t.partition.sat n).nr
    obtain ⟨y,hy⟩ := pair.nt
    obtain ⟨a,ha,lo,hi,V,subV,_,w,hw,lw,rw⟩ := h y hy x (sub hx)
    have diff : a≠n := by
      rintro rfl
      rw [c.group.1] at lo
      rw [c.group.2.1] at hi
      omega
    exact ⟨y,by rw [qn];exact hy,w,(t.partition.sat a).cols (subV hw),
      disjoint_left.mp (t.partition.disjoint_on_row ha hx diff) (subV hw),lw,rw⟩
  have left := away (c.available_p lp)
  have right := away (c.available_q lq)
  rw [c.group.1,c.group.2.1,show a-j.rev.val-1=j.val by rw [Fin.val_rev];omega,
    show b-k.rev.val=k.val+1 by rw [Fin.val_rev];omega] at left
  rw [c.group.1,c.group.2.1,show a-j.rev.val=j.val+1 by rw [Fin.val_rev];omega,
    show b-k.rev.val-1=k.val by rw [Fin.val_rev];omega] at right
  exact ⟨n,t.depth_test pr sub (by rw [pn];exact odd)
    (fun h => left (Or.inl h)) (fun h => right (Or.inr h)),pn,qn⟩

end OrderFour.Advance
