import OrderFour.Mutual
import OrderFour.CompletePaths
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {g f : X → Bool}

def Free (Q : Plan X q) (s : Finset X) (e : ℕ) (g : X → Bool) :=
  ∀ x ∈ s, ∀ y ∈ s, g x ≠ g y → ¬Q.clash e x y

def Different (s : Finset X) (f : X → Bool) := ∃ x ∈ s, ∃ y ∈ s, f x ≠ f y

omit [NeZero q] in
theorem Free.exhausted (Q : Plan X q) (s : Finset X) (g : X → Bool) (bounds : Bounded Q e) :
    Free Q s e g := by
  intro x _ _ _ _ c
  obtain ⟨i,hi,_⟩ := c
  exact (bounds x i (mem_filter.mp hi).1).not_ge (mem_filter.mp hi).2

theorem free_from_distinct (h : Mutual P Q s d e u v g f) (hq : 2 ≤ q)
    (fix : ∀ j, Constant Q (side s g j) e) (nc : ¬Constant Q s e) :
    Free Q s e g := by
  intro x hx y hy diff clash
  obtain ⟨i,hi⟩ := fix (g x)
  obtain ⟨j,hj⟩ := fix (g y)
  have hm : x ∈ side s g (g x) := mem_filter.mpr ⟨hx,rfl⟩
  have hn : y ∈ side s g (g y) := mem_filter.mpr ⟨hy,rfl⟩
  have sk := ((h.good (g x)).swap.exact.fixRight
    (fun w => P.seq x w.length)).fixed hq (j:=i)
    (fun _ ht => hi _ (mem_filter.mp ht).1) x (mem_filter.mpr ⟨hm,P.selfPass _ _⟩)
  have eq := (hi _ hm).symm.trans ((clash_if_skip clash sk).trans (hj _ hn))
  apply nc
  refine ⟨i,fun z hz => ?_⟩
  by_cases ex : g z=g x
  · exact hi z (mem_filter.mpr ⟨hz,ex⟩)
  · have ey : g z=g y := by
      have aux : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
      exact aux _ _ _ ex diff
    exact (hj z (mem_filter.mpr ⟨hz,ey⟩)).trans eq.symm

theorem Mutual.oppose (h : Mutual P Q s d e u v g f)
    (hp : 2 ≤ p) (free : Free Q s e g)
    {x y} (hx : x ∈ s) (hy : y ∈ s) (n : g x ≠ g y)
    (m : d ∈ P.marks x) (sk : d ∉ P.marks y) : False := by
  obtain ⟨i,ne⟩ := alternative hp (P.seq y d)
  obtain ⟨a,pa,atRoot⟩ := away P sk i
  let b := fun w : Word q => Q.seq x w.length
  let C := side s g (g x)
  have one := (h.good (g x)).exact.fixRight b
  have member : x ∈ keep Q C e b := mem_filter.mpr
    ⟨mem_filter.mpr ⟨hx,rfl⟩,Q.selfPass x e⟩
  have act := (one.dichotomy hp).resolve_right (by
    rintro ⟨_,fixed⟩
    exact (fixed _ member).1 m)
  obtain ⟨z,⟨hz,pz⟩,_⟩ := one a
  have mz := act z hz
  obtain ⟨zs,zx⟩ := mem_filter.mp (mem_filter.mp hz).1
  have nz : g z ≠ g y := by rw [zx];exact n
  have pre := h.beforeL z zs y hy
  have val := pz d (mem_filter.mpr ⟨mz,le_rfl⟩)
  rw [pre,atRoot] at val
  have fail := (h.pair _ zs _ hy nz (fun c => conflict c pz pa) (free _ zs _ hy nz)).2.1
  exact fail _ le_rfl pre (val ▸ ne) mz

theorem Mutual.allSkip (h : Mutual P Q s d e u v g f)
    (hp : 2 ≤ p) (free : Free Q s e g) (na : ¬Active P s d) :
    ∀ x ∈ s, d ∉ P.marks x := by
  unfold Active at na
  push Not at na
  obtain ⟨y,hy,sk⟩ := na
  intro x hx sel
  by_cases n : g x=g y
  · obtain ⟨z,hz,e⟩ := h.occupied (!(g x))
    have nz : g z ≠ g x := by rw [e]; simp
    by_cases k : d ∈ P.marks z
    · exact h.oppose hp free hz hy (n ▸ nz) k sk
    · exact h.oppose hp free hx hz nz.symm sel k
  · exact h.oppose hp free hx hy n sel sk

end OrderFour.Selections
