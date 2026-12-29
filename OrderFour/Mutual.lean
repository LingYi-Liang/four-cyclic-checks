import OrderFour.Double
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}

def Refuses (P : Plan X p) (d : ℕ) (x y : X) :=
  ∀ i ≥ d, prefixOf (P.seq x) i = prefixOf (P.seq y) i →
    P.seq x i ≠ P.seq y i → i ∉ P.marks x

structure Mutual (P : Plan X p) (Q : Plan X q) (s : Finset X) (d e u v : ℕ)
    (g f : X → Bool) : Prop where
  good : ∀ j, Valid P Q (side s g j) d e u v
  beforeL : ∀ x ∈ s, ∀ y ∈ s, prefixOf (P.seq x) d = prefixOf (P.seq y) d
  beforeR : ∀ x ∈ s, ∀ y ∈ s, prefixOf (Q.seq x) e = prefixOf (Q.seq y) e
  pair : ∀ x ∈ s, ∀ y ∈ s, g x ≠ g y → ¬P.clash d x y → ¬Q.clash e x y →
    f x=f y ∧ Refuses P d x y ∧ Refuses Q e x y

variable {g f : X → Bool}
omit [NeZero p] in
theorem Plan.flip {x y} (c : P.clash d x y) : P.clash d y x := by
  obtain ⟨i,a,b,h,e⟩ := c
  exact ⟨i,b,a,h.symm,e.symm⟩

omit [NeZero p] [NeZero q] in
theorem Mutual.swap (h : Mutual P Q s d e u v g f) : Mutual Q P s e d v u g f := by
  refine ⟨fun i => (h.good i).swap,h.beforeR,h.beforeL,?_⟩
  intro x hx y hy n q p
  obtain ⟨c,b,t⟩ := h.pair _ hx _ hy n p q
  exact ⟨c,t,b⟩

theorem Mutual.occupied (h : Mutual P Q s d e u v g f) (j : Bool) :
    ∃ x ∈ s, g x=j := by
  have ne : 0 < (side s g j).card := by
    rw [(h.good j).size]
    exact Nat.mul_pos (Nat.pow_pos (NeZero.pos p)) (Nat.pow_pos (NeZero.pos q))
  obtain ⟨x,hx⟩ := card_pos.mp ne
  exact ⟨x,mem_filter.mp hx⟩

omit [NeZero p] in
theorem alternative (hp : 2 ≤ p) (i : Fin p) : ∃ j, j ≠ i := by
  by_cases a : i.val=0
  · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp [a] at this⟩
  · exact ⟨⟨0,by omega⟩,fun e => a (congrArg Fin.val e.symm)⟩

def Active (P : Plan X p) (s : Finset X) (d : ℕ) := ∀ x ∈ s, d ∈ P.marks x

def Constant (P : Plan X p) (s : Finset X) (d : ℕ) := ∃ i, ∀ x ∈ s, P.seq x d=i

omit [NeZero p] in
/-- A skipped object survives a change to the root target. -/
theorem away (P : Plan X p) {x : X} (sk : d ∉ P.marks x) (i : Fin p) :
    ∃ a, P.pass d x a ∧ a (prefixOf (P.seq x) d)=i := by
  let t := fun w : Word p => P.seq x w.length
  refine ⟨setAt t d i,(pass_set _ _).mpr ⟨fun h => (sk h).elim,P.selfPass _ _⟩,?_⟩
  simp [setAt]

theorem Mutual.align (h : Mutual P Q s d e u v g f) (hp : 2≤p) {j}
    (act : Active P (side s g j) d) : Active P s d := by
  intro x hx
  by_contra sk
  have n : g x ≠ j := fun he => sk (act x (mem_filter.mpr ⟨hx,he⟩))
  obtain ⟨i,ne⟩ := alternative hp (P.seq x d)
  obtain ⟨a,pa,eq⟩ := away P sk i
  let b := fun w : Word q => Q.seq x w.length
  obtain ⟨y,⟨hy,py,qy⟩,_⟩ := (h.good j).exact a b
  have dy := act _ hy
  obtain ⟨my,gy⟩ := mem_filter.mp hy
  have pre := h.beforeL y my x hx
  have letter := py d (mem_filter.mpr ⟨dy,le_rfl⟩)
  rw [pre,eq] at letter
  have fail := (h.pair y my x hx (by rw [gy]; exact n.symm)
    (fun e => conflict e py pa) (fun e => conflict e qy (Q.selfPass _ _))).2.1
  exact fail _ le_rfl pre (letter ▸ ne) dy

omit [NeZero p] [NeZero q] in
theorem Mutual.later {w} (h : Mutual P Q s d e u v g f)
    (val : ∀ j, Valid P Q (side (child P s d w) g j) (d+1) e (u-1) v) :
    Mutual P Q (child P s d w) (d+1) e (u-1) v g f := by
  refine ⟨val,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    rw [prefixOf,prefixOf,ex,ey,h.beforeL _ hx _ hy]
  · exact fun _ hx _ hy => h.beforeR _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
  · intro x hx y hy n a b
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    obtain ⟨same,l,r⟩ := h.pair _ hx _ hy n
      (fun c => a (Plan.clash_later c (ex.trans ey.symm))) b
    exact ⟨same,fun i le => l i (by omega),r⟩

end OrderFour.Selections
