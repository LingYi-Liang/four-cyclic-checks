import OrderFour.ThirdRow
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

variable {g} (aux : Extra g s n x y)

omit [Fintype ι] in
theorem Interior.represent (gm : sameGroup t.dep j k D m) (hx : x ∈ P m)
    (hz : z ∈ P m) (hw : w ∈ Q m) :
    contrast M e x z w=contrast M e x z (f m) :=
  (vertical_cross t.eq t.odd e _ _ _ _).mp (t.relative gm _ hx _ hz _ hw _ (t.repr m))

include g red in
theorem OppositeBlocks.on_sign (nz : g.H u 0≠0) (gm : sameGroup t.dep j k D m)
    (lab : t.key m=location t i u 0) (pm : P m=P i)
    (hw : w ∈ Q m) :
    contrast M e g.x g.z w=contrast M e g.x g.z (f i) := by
  have eq : panel t i g.x g.z u 0=panel t i g.x g.z 0 0 := by
    rw [g.scale,g.scale,matching_edge g.diag (g.base red) nz]
  have base : panel t i g.x g.z 0 0=t.coeff g.x g.z (t.key i) := by simp [panel,orbit]
  have copy := g.data.copy red m gm (by rw [pm]) (by rw [lab];exact eq.trans base)
  exact (mem_filter.mp (copy.2 hw)).2

include aux red in
theorem Extra.off_sign (l : g.H u 0=0) (gm : sameGroup t.dep j k D m)
    (lab : t.key m=location t i u 0) (pm : P m=P n)
    (hw : w ∈ Q m) :
    contrast M e g.x y w= -contrast M e g.x y (f n) := by
  have eq := aux.opposite red l
  change t.coeff x y (location t i u 0)= -t.coeff x y (location t i 0 s) at eq
  have xm : x ∈ P m := by rw [pm];exact aux.second
  have ym : y ∈ P m := by rw [pm];exact aux.hy
  have mx := g.data.group.2.2 aux.first
  have sz := (t.partition.sat m).size.trans (t.partition.sat n).size.symm
  rw [pm] at sz
  have width := Nat.mul_left_cancel (card_pos.mpr (t.partition.sat n).nr) sz
  rw [← lab,← aux.key,t.single red mx aux.left aux.right gm xm,
    t.single red mx aux.left aux.right aux.used aux.second,
    Rect.weight,Rect.weight,if_pos ⟨xm,ym⟩,if_pos ⟨aux.second,aux.hy⟩,
    width,← mul_neg] at eq
  have raw : contrast M e x y (f m)= -contrast M e x y (f n) :=
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr (card_pos.mpr (t.partition.sat n).nt).ne') eq
  have rep := (t.represent gm xm ym hw).trans raw
  unfold contrast at rep
  rw [same_sign t.eq e (mem_filter.mp aux.hx).2 w,
    same_sign t.eq e (mem_filter.mp aux.hx).2 (f n)] at rep
  exact rep

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem select_side (t : Interior M A B D e P Q f π ρ j k)
    {r l : ZMod N → Bool} (gate : Switch M A B e D T r l)
    (hx : x ∈ D) (hz : z ∈ D) (ne : r x≠r z)
    (v : ℤ) (values : v=1 ∨ v= -1) :
    ∃ a, ∀ w ∈ half T l a, contrast M e x z w=v := by
  have ex (b : Bool) : ∃ y ∈ T, l y=b := by
    obtain ⟨u,m⟩ := (gate.cols b).nt
    exact ⟨u,mem_filter.mp m⟩
  obtain ⟨y,my,ey⟩ := ex false
  obtain ⟨w,mw,ew⟩ := ex true
  have diff : contrast M e x z y ≠ contrast M e x z w := by
    rw [Ne,equal_tone t gate hx hz my mw ne,ey,ew];decide
  obtain ⟨a,ma,eq⟩ : ∃ a ∈ T, contrast M e x z a=v := by
    have := pair_values x z y M e
    have := pair_values x z w M e
    by_cases h : contrast M e x z y=v
    · exact ⟨y,my,h⟩
    exact ⟨w,mw,by omega⟩
  refine ⟨l a,fun b hb => ?_⟩
  exact ((equal_tone t gate hx hz (mem_filter.mp hb).1 ma ne).mpr (mem_filter.mp hb).2).trans eq

end OrderFour.Advance
