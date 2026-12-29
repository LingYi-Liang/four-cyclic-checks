import OrderFour.ColourIndicators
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



open Changes

variable (g : ManyColours t i)


variable {g} (blocks : DoublePattern g) (opposite : Opposite g) {l n : ι}


variable {v : Fin p} {w' : Fin q} (a0 : OpenCorner g m u v s w')



variable {a0} (W₀ : Window a0 l n) (pr : Primes p q)


include blocks pr
theorem DoublePattern.crossed (c : ZMod 4)
    (d : g.row u≠g.col s) (a : g.row v=g.col s) (b : g.row u=g.col w') :
    indicatorAt t i c u s + indicatorAt t i c v w' =
      indicatorAt t i c v s + indicatorAt t i c u w' := by
  obtain ⟨l,ls⟩ := (show ∃ m, StateAt t i m v s from (g.present _ _).mpr a)
  obtain ⟨n,ns⟩ := (show ∃ m, StateAt t i m u w' from (g.present _ _).mpr b)
  by_cases first : occupied t i u s
  · obtain ⟨m,gm,key⟩ := first
    have o : OpenCorner g m u v s w' := ⟨gm,key,d,a,b⟩
    obtain ⟨win⟩ := o.window pr ls ns
    exact win.indicators blocks pr c
  obtain ⟨m,gm,key⟩ := show occupied t i v w' from Classical.byContradiction fun none =>
    first ((blocks.exact pr d a b).mpr none)
  have d' : g.row v≠g.col w' := by rw [a,← b];exact d.symm
  have o : OpenCorner g m v u w' s := ⟨gm,key,d',b,a⟩
  obtain ⟨win⟩ := o.window pr ns ls
  exact (add_comm _ _).trans ((win.indicators blocks pr c).trans (add_comm _ _))

theorem DoublePattern.additive (c : ZMod 4) : Additive (indicatorAt t i c) := by
  apply extend_rule g.row g.col blocks.rows blocks.cols
  intro a b s w ab sw
  have b0 : ∀ a b c : Bool, a≠b → a≠c → b=c := by decide
  by_cases eq : g.row a=g.col s
  · have z : g.row b=g.col w := b0 _ _ _ ab (by rw [eq];exact sw)
    have ne : g.row a≠g.col w := by rw [eq];exact sw
    have rel := blocks.crossed pr c ne z eq
    omega
  have u : g.row b=g.col s := b0 _ _ _ ab eq
  have v : g.row a=g.col w := b0 _ _ _ (Ne.symm eq) sw
  exact (blocks.crossed pr c eq u v).trans (add_comm _ _)

theorem DoublePattern.ray :
    (∀ a, SeenAt t i (colour t.eq (f i)) a 0) ∨
      ∀ b, SeenAt t i (colour t.eq (f i)) 0 b := by
  let C := colour t.eq (f i)
  have p := (blocks.additive pr C).binary (by
    intro a b;unfold indicatorAt;split <;> simp)
  have home : SeenAt t i C 0 0 :=
    ⟨i,g.group,by simp [location],mem_image_of_mem _ (t.repr _)⟩
  have get (a b) (same : indicatorAt t i C a b=indicatorAt t i C 0 0) :
      SeenAt t i C a b := by
    by_contra no
    rw [indicatorAt,indicatorAt,if_neg no,if_pos home] at same
    contradiction
  exact p.imp (fun l a => get a 0 (l a 0 0)) (fun l b => get 0 b (l 0 b 0))

/-- Realize an occupied colour by its own whole wave or by the
specified half of the column set after a valid restoration. -/
theorem DoublePattern.select {c : ZMod 4} (entry : SeenAt t i c u s) :
    ∃ T, Available M A B D e P Q (sameGroup t.dep j k D) T ∧ Saturated A B (twisted (shearPhase e)) D T ∧
      (∀ y ∈ T, colour t.eq y=c ∧ (y.val:ZMod (index p q j k))=location t i u s) ∧
      (u=0 → s=0 → T=Q i) := by
  obtain ⟨m,gm,lab,mx⟩ := entry
  obtain ⟨y,hy,rfl⟩ := mem_image.mp mx
  by_cases eq : g.row u=g.col s
  · obtain ⟨n,gn,whole,key⟩ := g.point u s eq
    obtain ⟨x,hx⟩ := (t.partition.sat m).nr
    have same := t.separate g.reduced gm gn (lab.trans key.symm) hx
      (show x ∈ P n by rw [whole];exact gm.2.2 hx)
    subst n
    have sat := t.partition.sat m
    rw [whole] at sat
    refine ⟨Q m,Or.inl ⟨m,gm,whole,rfl⟩,sat,fun z hz => ?_,?_⟩
    · exact ⟨(g.same_column whole z hz).trans (g.same_column whole y hy).symm,
        (t.address gm hz).trans lab⟩
    rintro rfl rfl
    rw [g.reduced m gm whole i g.group g.full (by simpa [location] using lab)]
  obtain ⟨v,hv⟩ := onto_bool blocks.rows (g.col s)
  obtain ⟨w,hw⟩ := onto_bool blocks.cols (g.row u)
  have hole : OpenCorner g m u v s w := ⟨gm,lab,eq,hv,hw.symm⟩
  obtain ⟨⟨n,gn,pn,qn⟩,r,b,gate,l,h⟩ := hole.restorable pr
  have mem : y ∈ half (Q m) b (b y) := mem_filter.mpr ⟨hy,rfl⟩
  refine ⟨_,Or.inr ⟨m,n,gm,gn,qn,r,b,gate,l,h.trans pn.symm,b y,rfl⟩,gate.cols (b y),?_,?_⟩
  · intro z hz
    exact ⟨many t.eq (gate.cols _).rank g.many hz mem,(t.address gm (mem_filter.mp hz).1).trans lab⟩
  rintro rfl rfl
  exact (eq g.home).elim

end OrderFour.Advance
