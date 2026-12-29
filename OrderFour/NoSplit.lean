import OrderFour.SeparateRoots
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {g f : X → Bool}

private theorem opposite (a b c : Bool) (ne : a ≠ b) : c=a ∨ c=b := by
  revert a b c;decide

theorem Mutual.label_constant (h : Mutual P Q s d e u v g f)
    (free : Free Q s e g) (sk : ∀ x ∈ s, d ∉ P.marks x)
    {x y} (hx : x ∈ s) (hy : y ∈ s) (n : g x ≠ g y) (diff : P.seq x d ≠ P.seq y d)
    (w) (hw : w ∈ s) (same : g w = g x) : f w=f x := by
  let a := fun l : Word p => P.seq w l.length
  let b := fun l : Word q => Q.seq y l.length
  have one := (h.good (g y)).exact.fixRight b
  obtain ⟨z,⟨hz,pz⟩,_⟩ := one a
  have my : y ∈ keep Q (side s g (g y)) e b :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hy,rfl⟩,Q.selfPass y e⟩
  obtain ⟨zs,zy⟩ := mem_filter.mp (mem_filter.mp hz).1
  have yz := one.if_skip my (sk y hy) z hz
  have nz : g x ≠ g z := by rw [zy];exact n
  have wz : g w ≠ g z := by rw [same];exact nz
  have q1 := (h.pair w hw z zs wz (fun c => conflict c (P.selfPass w d) pz)
    (free w hw z zs wz)).1
  have q2 := (h.pair x hx z zs nz
    (fun c => diff ((clash_if_skip c (sk _ hx)).trans yz.symm))
    (free x hx z zs nz)).1
  exact q1.trans q2.symm

theorem Mutual.common_or_fixed (h : Mutual P Q s d e u v g f)
    (hp : 2 ≤ p) (free : Free Q s e g) (var : Different s f)
    (na : ¬Active P s d) : Constant P s d := by
  have sk := h.allSkip hp free na
  have flat (x) (hx : x ∈ s) (y) (hy : y ∈ s) (n : g x ≠ g y) :
      P.seq x d=P.seq y d := by
    by_contra bad
    have fx := (h.pair x hx y hy n (fun c => bad (clash_if_skip c (sk x hx)))
      (free _ hx _ hy n)).1
    have same (w) (hw : w ∈ s) : f w=f x := by
      rcases opposite _ _ (g w) n with e|e
      · exact h.label_constant free sk hx hy n bad w hw e
      · exact (h.label_constant free sk hy hx n.symm (Ne.symm bad) w hw e).trans fx.symm
    obtain ⟨u,hu,v,hv,ne⟩ := var
    exact ne ((same u hu).trans (same v hv).symm)
  obtain ⟨x,hx,ex⟩ := h.occupied false
  obtain ⟨y,hy,ey⟩ := h.occupied true
  refine ⟨P.seq x d,fun z hz => ?_⟩
  cases e : g z with
  | true => exact flat _ hz _ hx (by simp [ex,e])
  | false =>
    exact (flat _ hz _ hy (by simp [e,ey])).trans (flat _ hy _ hx (by simp [ex,ey]))

omit [NeZero p] in
private theorem common_prefix {α : X → Atoms.Stream p} {s : Finset X} {d : ℕ}
    (ne : s.Nonempty)
    (e : ∀ x ∈ s, ∀ y ∈ s, prefixOf (α x) d=prefixOf (α y) d) :
    ∃ a, ∀ x ∈ s, prefixOf (α x) d=a := by
  obtain ⟨y,hy⟩ := ne
  exact ⟨_, fun x hx => e x hx y hy⟩

theorem Mutual.fixed_side (h : Mutual P Q s d e u v g f) (hp : 2≤p) (hq : 2≤q)
    (al : ¬Active P s d) (ar : ¬Active Q s e) (j) :
    Constant P (side s g j) d ∨ Constant Q (side s g j) e := by
  obtain ⟨x,hx,_⟩ := h.occupied j
  have ne : s.Nonempty := ⟨x,hx⟩
  obtain ⟨m,hm⟩ := common_prefix ne h.beforeL
  obtain ⟨n,hn⟩ := common_prefix ne h.beforeR
  rcases (h.good j).ready hp hq (l:=m) (r:=n)
    (fun _ hy => hm _ (mem_filter.mp hy).1)
    (fun _ hy => hn _ (mem_filter.mp hy).1) with (sel|⟨i,fixed⟩)|(sel|⟨i,fixed⟩)
  · exact (al (h.align hp (j:=j) sel)).elim
  · exact Or.inl ⟨i,fun _ hy => (fixed _ hy).2⟩
  · exact (ar (h.swap.align hq (j:=j) sel)).elim
  · exact Or.inr ⟨i,fun _ hy => (fixed _ hy).2⟩

theorem Mutual.half (h : Mutual P Q s d e u v g f) (hp : 2≤p) (hq : 2≤q)
    (var : Different s f) (al : ¬Active P s d) (ar : ¬Active Q s e)
    (nl : ¬Constant P s d) (nr : ¬Constant Q s e) :
    ∃ j, Constant P (side s g j) d := by
  by_contra bad
  have both (j) : Constant Q (side s g j) e :=
    (h.fixed_side hp hq al ar j).resolve_left (fun he => bad ⟨j,he⟩)
  exact nl (h.common_or_fixed hp (free_from_distinct h hq both nr) var al)

end OrderFour.Selections
