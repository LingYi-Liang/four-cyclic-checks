import OrderFour.CornerNeighbours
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
variable [Fintype ι]



variable {t} {H : Fin p → Fin q → ℤ}

variable (v : Witness t i x z) (red : t.Reduced) (full : P i=D) {c : ZMod 4}

variable (diag : Diagonal H)
    (scale : ∀ u s, panel t i x z u s=((Q i).card:ℤ)*H u s)

open Changes

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem reverse_split (sp : Spectral A B) (eq : N=4*M) (odd : Odd M)
    (sub : R ⊆ D)
    (r : Saturated A B (twisted (shearPhase e)) R T)
    (s : Saturated A B (twisted (shearPhase e)) (D \ R) T)
    (ann : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ T, ∀ w ∈ T, (↑M:ZMod N) ∣ (x-z)*(y-w)) :
    ∃ a b, Switch M A B e D T a b ∧ half D a false=R ∧ half D a true=D \ R := by
  have un : R ∪ (D \ R)=D := union_sdiff_of_subset sub
  have dj : Disjoint R (D \ R) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have r' := r.reverse (Pairing.signed sp eq e)
  have s' := s.reverse (Pairing.signed sp eq e)
  rw [transpose_shear] at r' s'
  obtain ⟨b,a,g,l,u⟩ := preliminary sp.symm eq odd r' s' dj (by
    rw [un]
    intro y hy w hw x hx z hz
    rw [mul_comm (y-w)]
    exact ann x hx z hz y hy w hw)
  rw [un] at g l u
  exact ⟨a,b,g.reverse sp.symm eq,l,u⟩

include v full in
omit [Fintype ι] in
theorem Witness.other_colour (h : (patch t.eq D c).Nonempty)
    (hy : y ∈ D \ patch t.eq D c) (hw : w ∈ D \ patch t.eq D c) :
    colour t.eq y=colour t.eq w := by
  obtain ⟨a,m⟩ := h
  obtain ⟨da,ca⟩ := mem_filter.mp m
  obtain ⟨dy,cy⟩ := mem_sdiff.mp hy
  obtain ⟨dw,cw⟩ := mem_sdiff.mp hw
  have ny : colour t.eq y ≠ c := fun e => cy (mem_filter.mpr ⟨dy,e⟩)
  have nw : colour t.eq w ≠ c := fun e => cw (mem_filter.mpr ⟨dw,e⟩)
  have col (u) (hu : u ∈ D) := v.colours u (show u ∈ P i by rw [full];exact hu)
  have := col y dy
  have := col w dw
  have := col a da
  grind

include v full in
omit [Fintype ι] in
theorem Witness.complement (gm : sameGroup t.dep j k D m) (pc : P m=patch t.eq D c)
    (size : D.card=2*(P m).card) :
    Saturated A B (twisted (shearPhase e)) (D \ P m) (Q m) := by
  have sat := t.partition.sat m
  have equal : (D \ P m).card=(P m).card := by
    rw [card_sdiff_of_subset gm.2.2];omega
  refine ⟨sdiff_subset.trans t.sub,sat.cols,card_pos.mp (by rw [equal];exact card_pos.mpr sat.nr),
    sat.nt,?_,by rw [equal];exact sat.size⟩
  have sig : RankOne (vertical M e) (D \ P m) (Q m) := by
    rw [pc]
    exact one_rank t.eq t.odd (fun _ hy _ hw =>
      v.other_colour full (pc ▸ sat.nr) hy hw)
  exact (rank_iff t.eq t.odd e (fun _ hx _ hz _ hy _ hw =>
    t.divisor gm (mem_sdiff.mp hx).1 (mem_sdiff.mp hz).1 hy hw)).mpr sig

include v red full diag scale in
theorem Witness.restore (p0 : Primes p q) (gm : sameGroup t.dep j k D m)
    (pc : P m=patch t.eq D c) (size : D.card=2*(P m).card) {u : Fin p} {s : Fin q}
    (pos : t.key m=location t i u s) :
    (∃ m', P m'=D \ P m ∧ Q m'=Q m) ∧
      ∃ a b, Switch M A B e D (Q m) a b ∧ half D a false=P m ∧ half D a true=D \ P m := by
  have extra := v.complement full gm pc size
  have odd : (D \ P m).card%2=1 := by
    have yes := t.shape m gm
    have pos := card_pos.mpr (t.partition.sat m).nr
    have o := yes.resolve_right (by intro h;rw [h] at size pos;omega)
    rw [card_sdiff_of_subset gm.2.2];omega
  refine ⟨?_,reverse_split t.sp t.eq t.odd gm.2.2 (t.partition.sat m) extra
    (fun _ hx _ hz _ hy _ hw => t.divisor gm hx hz hy hw)⟩
  have eq := t.eq.trans (congrArg (4*·) t.size)
  apply two_neighbours eq p0 t.sp t.partition t.dep m _ _ gm.2.2 extra odd
  · exact fun y hy => (v.adjacent red full diag scale gm pos y hy).1
  · exact fun y hy => (v.adjacent red full diag scale gm pos y hy).2
  · rw [gm.1,gm.2.1];exact t.level
  · rw [gm.1,gm.2.1];exact t.whole

end OrderFour.Advance
