import OrderFour.TwoLevels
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





variable {t} [Fintype ι] (v : Quiet t i x z y) (red : t.Reduced)

omit [Fintype ι] [NeZero q] in
theorem relative_counts {R : Finset (ZMod N)} {u w : ι} {d : ℕ}
    (t : Interior M A B D e P Q f π ρ j k) (mx : x ∈ P u) (mz : x ∈ P w)
    (same : P w=R) (al : Aligned M q b d R π j (f u) (f w)) :
    EqualCounts R (fun a => digitsOf π a j.rev.val)
      (fun a => colourSign M e a (f u)*colourSign M e a (f w)) := by
  have ne : u≠w := by
    intro he
    apply al.change
    rw [he]
    unfold Same;rw [sub_self];exact dvd_zero _
  have dj := t.partition.disjoint_on_row mx mz ne
  have sat := t.partition.sat w
  rw [same] at sat
  have miss := disjoint_left.mp dj (t.repr u)
  exact al.uniform sat.nr (sat.outside (deformed t.sp t.eq e) (t.repr _)
    ((t.partition.sat _).cols (t.repr u)) miss)

omit [Fintype ι] [NeZero p] in
theorem relative_counts_q {R : Finset (ZMod N)} {u w : ι} {d : ℕ}
    (t : Interior M A B D e P Q f π ρ j k) (mx : x ∈ P u) (mz : x ∈ P w)
    (same : P w=R) (al : Aligned M p a d R ρ k (f u) (f w)) :
    EqualCounts R (fun a => digitsOf ρ a k.rev.val)
      (fun a => colourSign M e a (f u)*colourSign M e a (f w)) := by
  have ne : u≠w := by
    intro he
    apply al.change
    rw [he]
    unfold Same;rw [sub_self];exact dvd_zero _
  have dj := t.partition.disjoint_on_row mx mz ne
  have sat := t.partition.sat w
  rw [same] at sat
  have miss := disjoint_left.mp dj (t.repr u)
  exact al.uniform sat.nr (sat.outside (deformed t.sp t.eq e) (t.repr _)
    ((t.partition.sat _).cols (t.repr u)) miss)

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem sign_nonzero (e : Bool) (M : ℕ) (x y w : ZMod N) :
    colourSign M e x y*colourSign M e x w≠0 := by
  unfold colourSign
  split_ifs <;> norm_num

omit [NeZero p] [NeZero q] [Fintype ι] in
theorem plain_counts {s : ℕ} (d : ZMod N → Fin s) (u w : ZMod N)
    (same : EqualCounts (colourClass t x) d
      (fun a => colourSign M e a u*colourSign M e a w)) : Balanced (colourClass t x) d := by
  apply equal_plain same (sign_nonzero e M x u w)
  intro a ha
  have eq := (mem_filter.mp ha).2
  rw [same_sign t.eq e eq u,same_sign t.eq e eq w]

include v red
theorem Quiet.low (u : Fin p) (s : Fin q)
    (positive : vTable t i x z u s=smallWeight t i x) :
    ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧ P m=D := by
  rcases v.data red u s with zero|⟨m,g,eq,mx⟩
  · exact (v.size.1.ne (zero.symm.trans positive)).elim
  rcases mx with pair|pair
  · exact ⟨m,g,eq,pair.1⟩
  exact (v.size.2.ne (positive.symm.trans pair.2)).elim

theorem Quiet.high (u : Fin p) (s : Fin q)
    (positive : vTable t i x z u s=B.card) :
    ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧ P m=colourClass t x := by
  rcases v.data red u s with zero|⟨m,g,eq,mx⟩
  · exact ((v.size.1.trans v.size.2).ne (zero.symm.trans positive)).elim
  rcases mx with pair|pair
  · exact (v.size.2.ne (pair.2.symm.trans positive)).elim
  exact ⟨m,g,eq,pair.1⟩

theorem Quiet.mixP {u w : Fin p} {s : Fin q} (ne : u≠w)
    (low : vTable t i x z u s=smallWeight t i x) (high : vTable t i x z w s=B.card) :
    Balanced (colourClass t x) (fun a => digitsOf π a j.rev.val) := by
  obtain ⟨r,_,hr,full⟩ := v.low red _ _ low
  obtain ⟨m,_,hm,one⟩ := v.high red _ _ high
  have a := t.near_p (R:=colourClass t x) (filter_subset _ _) (y:=f r) (w:=f m) hr hm ne
  exact plain_counts (t:=t) (x:=x) _ _ _ (relative_counts t (by rw [full];exact v.hx)
    (by rw [one];exact v.left_mem) one a)

theorem Quiet.mixQ {u : Fin p} {s w : Fin q} (ne : s≠w)
    (low : vTable t i x z u s=smallWeight t i x) (high : vTable t i x z u w=B.card) :
    Balanced (colourClass t x) (fun a => digitsOf ρ a k.rev.val) := by
  obtain ⟨r,_,hr,full⟩ := v.low red _ _ low
  obtain ⟨m,_,hm,one⟩ := v.high red _ _ high
  have a := t.near_q (R:=colourClass t x) (filter_subset _ _) (y:=f r) (w:=f m) hr hm ne
  exact plain_counts (t:=t) (x:=x) _ _ _ (relative_counts_q t (by rw [full];exact v.hx)
    (by rw [one];exact v.left_mem) one a)

end OrderFour.Advance
