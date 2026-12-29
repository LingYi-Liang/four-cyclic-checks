import OrderFour.ForcedPrefix
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {S U V Z : Finset (Place N)}
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {i : Fin p}
variable {ρ : ZMod N →+* ZMod (q^b)} {k : Fin b}
variable {f g : ZMod N → Bool}
variable (env : Setting p q a b M A B)

def Listed (S : Finset (Place N)) (r s : ℕ) (R T : Finset (ZMod N)) :=
  ∃ i ∈ S, i.row.l=r ∧ i.row.r=s ∧ i.row.pts=R ∧ i.col.pts=T

omit [NeZero N] [NeZero p] [NeZero q] in
theorem Listed.swap (h : Listed S r s R T) : Listed (exchange S) s r R T := by
  obtain ⟨i,hi,x,y,z,w⟩ := h
  exact ⟨i.swap,mem_map.mpr ⟨_,hi,rfl⟩,y,x,z,w⟩

omit [NeZero p] [NeZero q] in
theorem Listed.find (h : Listed S r s R T) (old : Stage p q a b A B e S)
    (left : r+u=a) (right : s+v=b)
    (row : Root p q r s A D) (col : Root p q u v B W) (l : R ⊆ D) (k : T ⊆ W) :
    (⟨⟨r,s,D,R⟩,⟨u,v,W,T⟩⟩ : Place N) ∈ S := by
  obtain ⟨⟨⟨r',s',D',R'⟩,⟨u',v',W',T'⟩⟩,hi,m,n,z,w⟩ := h
  change r'=r at m
  change s'=s at n
  change R'=R at z
  change T'=T at w
  subst r' s' R' T'
  have g := old.legal _ hi
  have u0 : r+u'=a := g.left
  have v0 : s+v'=b := g.right
  have a0 : u'=u := by omega
  have b0 : v'=v := by omega
  subst u' v'
  have d0 : D'=D := g.rows.shape.unique_containing row g.sat.nr g.rows.inside l
  have w0 : W'=W := g.cols.shape.unique_containing col g.sat.nt g.cols.inside k
  subst D' W'
  exact hi

omit [NeZero p] [NeZero q] in
theorem Gate.find_rows (gate : Gate p q a b M A B D W e f g r s u v)
    (old : Stage p q a b A B e S)
    (one : Listed S r s (half D f false) W) (two : Listed S r s (half D f true) W) :
    family (rowGate D W f r s u v) ⊆ S := by
  intro k hk
  obtain ⟨i,rfl⟩ := mem_family.mp hk
  have t : Listed S r s (half D f i) W := by cases i; exact one;exact two
  exact t.find old gate.left gate.right gate.row gate.col (filter_subset _ _) Subset.rfl

omit [NeZero p] [NeZero q] in
theorem Gate.find_cols (gate : Gate p q a b M A B D W e f g r s u v)
    (old : Stage p q a b A B e S)
    (one : Listed S r s D (half W g false)) (two : Listed S r s D (half W g true)) :
    family (colGate D W g r s u v) ⊆ S := by
  intro k hk
  obtain ⟨i,rfl⟩ := mem_family.mp hk
  have t : Listed S r s D (half W g i) := by cases i; exact one;exact two
  exact t.find old gate.left gate.right gate.row gate.col Subset.rfl (filter_subset _ _)

omit [NeZero q] in
theorem StripMove.find (st : StripMove q b M A B D W R T e π j s v) (dv : p^a ∣ N)
    (old : Stage p q a b A B e S) (each : ∀ i, Listed S j.rev.val s R (part π T j i)) :
    family (colStrip D W R T π j s v) ⊆ S := by
  intro k hk
  obtain ⟨i,rfl⟩ := mem_family.mp hk
  exact (each i).find old (u:=j.val+1) (v:=v) (by rw [Fin.val_rev];omega) st.total
    st.row (st.col.child dv i) st.band.sub
    (filter_subset_filter (fun y => digitsOf π y j.val=i) st.small)

include env in
theorem Lowest.refuse (m : Lowest M A B e π ρ S) (l : Root p q j.rev.val s A D)
    (bs : s≤b) (vary : Dynamic ρ s R) (band : Band A B D R T M q b e π j)
    (each : ∀ i, Listed S j.rev.val s R (part π T j i)) : False := by
  have r (y) (hy : y ∈ T) (w) (hw : w ∈ T) : Same q (b-s) y w :=
    vary.pin env.hq env.swap.divleft
      (fun _ hx _ hz => (l.common (band.sub hx) (band.sub hz)).2)
      (fun _ hx _ hz => band.other _ hx _ hz y hy w hw)
  have l0 (y) (hy : y ∈ T) (w) (hw : w ∈ T) : Same p j.val y w :=
    same_from_digits π j.isLt.le ((band.right y hy).trans (band.right w hw).symm)
  obtain ⟨y,hy⟩ := (band.old 0).nt
  let W := around p q j.val (b-s) B y
  have st : StripMove q b M A B D W R T e π j s (b-s) :=
    ⟨l,root_around _ _ _ _ _ _,Nat.add_sub_of_le bs,around_contains band.subset
      (mem_filter.mp hy).1 l0 r,band⟩
  exact m.no_line env st (st.find env.divleft m.stage each)

end OrderFour.Process
