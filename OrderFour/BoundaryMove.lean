import OrderFour.Preliminary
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

open Changes

include t in
omit [Fintype ι] in
theorem Boundary.ann (hx : x ∈ D) (hz : z ∈ D)
    (same : addr p j.val y=addr p j.val w) :
    (↑M : ZMod N) ∣ (x-z)*(y-w) := by
  rw [addr,addr,ZMod.natCast_eq_natCast_iff] at same
  have col : Same p (j.val+1) y w := same_from_digits π j.isLt
    (from_mod (((cast_residue π _ j.isLt y).symm.trans same).trans (cast_residue π _ j.isLt w)))
  obtain ⟨l,r⟩ := t.parent hx hz
  rw [t.size,Nat.cast_mul]
  apply ((t.cop.pow a b).cast (R:=ZMod N)).mul_dvd
  · rw [Nat.cast_pow]; exact l.product col (by rw [Fin.val_rev];omega)
  · rw [Nat.cast_pow]; exact dvd_mul_of_dvd_left r _

omit [Fintype ι] in
theorem Boundary.split (two : B.card%4=2) (gi : AtDepth t.dep j D i) (wi : P i=D)
    (gk : AtDepth t.dep j D k) (wk : P k=D)
    (eq : label p j.val f i=label p j.val f k) (ne : i≠k) :
    ∃ r s, Switch M A B e D (Q i ∪ Q k) r s ∧
      half (Q i ∪ Q k) s false=Q i ∧ half (Q i ∪ Q k) s true=Q k ∧
      Q i ∪ Q k=B.filter (fun y => addr p j.val y=label p j.val f i) := by
  have a := t.partition.sat i
  have b := t.partition.sat k
  obtain ⟨x,hx⟩ := a.nr
  have sk : x ∈ P k := by rw [wk,← wi]; exact hx
  have dj := t.partition.disjoint_on_row hx sk ne
  rw [wi] at a
  rw [wk] at b
  have label_of (y) (hy : y ∈ Q i ∪ Q k) : addr p j.val y=label p j.val f i :=
    (mem_union.mp hy).elim (t.address gi) (fun s => (t.address gk s).trans eq.symm)
  obtain ⟨r,s,gate,fst,snd⟩ := preliminary t.sp t.eq t.odd a b dj
    (fun _ hx _ hz _ hy _ hw => t.ann hx hz ((label_of _ hy).trans (label_of _ hw).symm))
  refine ⟨r,s,gate,fst,snd,?_⟩
  ext y
  rw [mem_filter]
  constructor
  · exact fun m => ⟨union_subset a.cols b.cols m,label_of y m⟩
  · intro m
    have q : f i ∈ Q i ∪ Q k := mem_union_left _ (t.repr i)
    exact complete_label t.sp t.eq t.odd two gate m.1 q
      (fun _ hx _ hz => t.ann hx hz (m.2.trans (label_of _ q).symm))

/-- No reduction assumption. A double whole label can split.
Otherwise every state either has a fixed digit or occurs in a full
line of compatible actual states. -/
theorem Boundary.move (two : B.card%4=2) :
    (∃ i k, i≠k ∧ AtDepth t.dep j D i ∧ AtDepth t.dep j D k ∧ P i=D ∧ P k=D ∧
      ∃ r s, Switch M A B e D (Q i ∪ Q k) r s ∧
        half (Q i ∪ Q k) s false=Q i ∧ half (Q i ∪ Q k) s true=Q k ∧
        Q i ∪ Q k=B.filter (fun y => addr p j.val y=label p j.val f i)) ∨
    (∀ i, AtDepth t.dep j D i →
      (∃ l, ∀ x ∈ P i, digitsOf π x j.rev.val=l) ∨
      ∃ (r : Fin p → ι) (_d : Band A B D (P i) (univ.biUnion fun k => Q (r k)) M q b e π j),
        (∃ k, r k=i) ∧ Function.Injective r ∧
        ∀ k, AtDepth t.dep j D (r k) ∧ P (r k)=P i ∧
          Q (r k)=part π (univ.biUnion fun k => Q (r k)) j k) := by
  by_cases reduced : t.Reduced
  · exact Or.inr (fun _ hi => t.choose reduced hi)
  unfold Boundary.Reduced at reduced
  push Not at reduced
  obtain ⟨i,gi,wi,k,gk,wk,eq,ne⟩ := reduced
  exact Or.inl ⟨i,k,ne,gi,gk,wi,wk,t.split two gi wi gk wk eq ne⟩

end OrderFour.Advance
