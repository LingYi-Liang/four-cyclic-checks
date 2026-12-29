import OrderFour.EdgeDepth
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

variable (t : Boundary M q b A B D e P Q f π j)

omit [Fintype ι] in
theorem equal_address (π : ZMod N →+* ZMod (p^a)) (j : Fin a)
    (same : prefixOf (digitsOf π x) j.val=prefixOf (digitsOf π y) j.val)
    (letter : digitsOf π x j.val=digitsOf π y j.val) :
    addr p j.val x=addr p j.val y := by
  have e : prefixOf (digitsOf π x) (j.val+1)=prefixOf (digitsOf π y) (j.val+1) := by
    rw [prefixOf,prefixOf,same,letter]
  rw [addr,addr,ZMod.natCast_eq_natCast_iff]
  exact ((cast_residue π _ j.isLt x).trans (seq_mod _ _ _ e)).trans
    (cast_residue π _ j.isLt y).symm

omit [Fintype ι] in
theorem Boundary.unique (red : t.Reduced)
    (gi : AtDepth t.dep j D i) (gk : AtDepth t.dep j D k)
    (eq : label p j.val f i=label p j.val f k)
    (hx : x ∈ P i) (hz : x ∈ P k) : i=k := by
  by_contra ne
  have dj := disjoint_left.mp (t.partition.disjoint_on_row hx hz ne)
  rcases t.shape i gi with o|u
  · have mem := t.odd_label gi o _ ((t.partition.sat k).cols (t.repr k)) eq.symm
    exact dj mem (t.repr k)
  rcases t.shape k gk with o|v
  · have mem := t.odd_label gk o _ ((t.partition.sat i).cols (t.repr i)) eq
    exact dj (t.repr i) mem
  exact ne (red i gi u k gk v eq)

def Boundary.table (red : t.Reduced) :
    LastTable M A B e P Q f j.val (fun x => digitsOf π x j.rev.val) D where
  hp := t.hp
  sp := t.sp
  eq := t.eq
  odd := t.odd
  part := t.partition
  repr := t.repr
  order := fun _ hx _ hz ne => single_order π j t.hp t.cop
    (t.eq.trans (congrArg (4*·) t.size)) (t.parent hx hz).1 (t.parent hx hz).2 ne
  group := AtDepth t.dep j D
  relevant := fun _ hx _ hz ne _ h1 h2 => t.rel hx hz ne h1 h2
  isolated := fun _ gi _ gk eq _ hx hz => t.unique red gi gk eq hx hz

/-- In a reduced one-axis group every state either skips or is
one of the actual members of a complete line. The line is obtained
before any permutation tests are imposed. -/
theorem Boundary.choose (red : t.Reduced) (gi : AtDepth t.dep j D i) :
    (∃ l, ∀ x ∈ P i, digitsOf π x j.rev.val=l) ∨
    ∃ (r : Fin p → ι) (_d : Band A B D (P i) (univ.biUnion fun k => Q (r k)) M q b e π j),
      (∃ k, r k=i) ∧ Function.Injective r ∧
      ∀ k, AtDepth t.dep j D (r k) ∧ P (r k)=P i ∧
        Q (r k)=Advance.part π (univ.biUnion fun k => Q (r k)) j k := by
  obtain ⟨x,hx⟩ := (t.partition.sat i).nr
  by_cases const : ∀ y ∈ P i, digitsOf π x j.rev.val=digitsOf π y j.rev.val
  · exact Or.inl ⟨_,fun _ hy => (const _ hy).symm⟩
  push Not at const
  obtain ⟨z,hz,ne⟩ := const
  right
  have left (y) (hy : y ∈ P i) := common_prefix π t.div j.rev.isLt.le
    (t.parent (gi.2.2 hy) (gi.2.2 hx)).1
  obtain ⟨r,d,anchor,mem⟩ := (t.table red).group_line gi.2.2 hx hz ne
    (fun _ g => t.signs g) (fun _ g _ h => t.address g h) left
    (fun _ hy _ hw => (t.parent (gi.2.2 hy) (gi.2.2 hw)).2)
  have here (k) : f (r k) ∈ Advance.part π (univ.biUnion fun l => Q (r l)) j k := by
    rw [← (mem k).2.2]
    exact t.repr _
  have letter (k) := (mem_filter.mp (here k)).2
  refine ⟨r,d,?_,?_,mem⟩
  · let k := digitsOf π (f i) j.val
    refine ⟨k,t.unique red (mem k).1 gi ?_ (show x ∈ P (r k) by rw [(mem k).2.1];exact hx) hx⟩
    exact equal_address π j ((d.right _ (mem_filter.mp (here k)).1).trans anchor) (letter k)
  · intro k l eq
    exact (letter k).symm.trans ((congrArg (fun i => digitsOf π (f i) j.val) eq).trans (letter l))

end OrderFour.Advance
