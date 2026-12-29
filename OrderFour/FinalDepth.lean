import OrderFour.StartingStage
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
open Tiling Terminal
variable {p q a b : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Cyclic p q a b)} {S U V : Finset (Place (4*p^a*q^b))}
variable {π : Cyclic p q a b →+* ZMod (p^a)} {ρ : Cyclic p q a b →+* ZMod (q^b)}
variable (h : Primes p q)


include h in
theorem cyclic_setting (sp : Spectral A B) (two : B.card%4=2) :
    Setting p q a b (p^a*q^b) A B :=
  ⟨h.left,h.right,Nat.coprime_two_left.mp h.cp,Nat.coprime_two_left.mp h.cq,h.pq,
    Nat.mul_assoc _ _ _,rfl,sp,two⟩

variable (env : Setting p q a b (p^a*q^b) A B)
    (l : Least (p^a*q^b) A B e π ρ S)
    (col : Admissible (Nat.mul_assoc 4 (p^a) (q^b)) S)

include env l col h

theorem Least.final_level (i : ↥S) : Level a b i :=
  l.final_depth env h col _ i.property

theorem Least.terminal : LastStage h A B e (rowsOf S) (colsOf S) := by
  refine ⟨env.sp,env.two,l.stage.partition,?_⟩
  intro i
  obtain ⟨u,v⟩ := l.final_level h env col i
  have t := l.stage.legal _ i.property
  apply together h
  · intro x hx y hy
    exact (t.rows.common hx hy).1.before u.ge
  intro x hx y hy
  exact (t.rows.common hx hy).2.before v.ge

theorem Least.single (i : ↥S) : (rowsOf S i).card=1 := by
  have last := l.terminal h env col
  have cap := last.cap i
  have pos := card_pos.mpr (last.part.sat i).nr
  by_contra no
  have sz : (rowsOf S i).card=2 := by omega
  obtain ⟨j,_,eq,_,dj⟩ := last.mate sz
  have hi := l.stage.legal _ i.property
  have li := l.final_level h env col i
  have lj := l.final_level h env col j
  have root := hi.rows.shape
  rw [li.1,li.2] at root
  have same : Together i.val.row.parent :=
    together h (fun _ m _ n => (root.common m n).1) (fun _ m _ n => (root.common m n).2)
  have full : rowsOf S i=i.val.row.parent :=
    eq_of_subset_of_card_le hi.rows.inside ((same.cap h env.sp env.two root.sub).trans sz.ge)
  have sj := (last.part.sat j)
  rw [← eq] at sj
  obtain ⟨_,_,gate,one,two⟩ := preliminary env.sp env.eq env.odd (last.part.sat i) sj dj
    (fun x hx z hz _ _ _ _ => dvd_mul_of_dvd_left (last.same i x hx z hz) _)
  rw [← full] at root
  exact l.forbid_gate env root le_rfl le_rfl li lj rfl eq.symm gate one two

theorem Least.terminal_cell (i : ↥S) :
    ∃ x : ↥A, i.val=(beginAt p q a b B A x).turn := by
  have last := l.terminal h env col
  have li := l.final_level h env col i
  have one := l.single h env col i
  obtain ⟨x,m⟩ := card_eq_one.mp one
  have whole := last.whole one
  have hx : x ∈ A := (last.part.sat i).rows (by rw [m];simp)
  refine ⟨⟨x,hx⟩,?_⟩
  have hit : Listed S a b {x} B := by rw [← m];exact whole ▸ li.listed
  have occ := hit.find l.stage (Nat.add_zero _) (Nat.add_zero _)
    (root_around A p q a b x) (top_root _ _ _) (singleton_subset_iff.mpr
      (around_self _ _ _ _ hx)) Subset.rfl
  obtain ⟨y,hy⟩ := env.sp.symm.1
  exact l.stage.same (x:=x) (y:=y) i.property occ
    ⟨show x ∈ rowsOf S i by rw [m];simp,show y ∈ colsOf S i by rw [whole];exact hy⟩
    ⟨mem_singleton_self _,hy⟩

end OrderFour.Process
