import OrderFour.RootDigit
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {d : Wing N} {j k : Place N}
variable {S U V Z : Finset (Place N)}

variable {I : Type} [Fintype I] [DecidableEq I] {f : ZMod N → I}

def verticalFamily (l : Wing N) (u v : ℕ) (parents : I → Finset (ZMod N))
    (T : Finset (ZMod N)) (f : ZMod N → I) (i : I) : Place N :=
  ⟨l,⟨u,v,parents i,T.filter (fun y => f y=i)⟩⟩

def horizontalFamily (l : Wing N) (u v : ℕ) (parents : I → Finset (ZMod N))
    (T : Finset (ZMod N)) (f : ZMod N → I) (i : I) : Place N :=
  (verticalFamily l u v parents T f i).turn

variable {roots : I → Finset (ZMod N)}

omit [Fintype I] [NeZero N] in
theorem distinct_classes (non : ∀ i, (T.filter fun y => f y=i).Nonempty) :
    Function.Injective (fun i => T.filter fun y => f y=i) := by
  intro i j eq
  obtain ⟨x,hx⟩ := non i
  have h := (mem_filter.mp hx).2
  dsimp only at eq
  rw [eq] at hx
  exact h.symm.trans (mem_filter.mp hx).2

omit [Fintype I] [NeZero N] in
theorem vertical_inj (d : Wing N) (u v : ℕ) (roots : I → Finset (ZMod N))
    (non : ∀ i, (T.filter fun y => f y=i).Nonempty) :
    Function.Injective (verticalFamily d u v roots T f) :=
  fun _ _ e => distinct_classes non (congrArg (fun k => k.col.pts) e)

omit [Fintype I] [NeZero N] in
theorem horizontal_inj (d : Wing N) (u v : ℕ) (roots : I → Finset (ZMod N))
    (non : ∀ i, (T.filter fun y => f y=i).Nonempty) :
    Function.Injective (horizontalFamily d u v roots T f) :=
  fun _ _ e => distinct_classes non (congrArg (fun k => k.row.pts) e)

theorem column_section (old : ValidWing p q A d)
    (post : ∀ i, ValidWing p q B ⟨u,v,roots i,T.filter (fun y => f y=i)⟩)
    (left : d.l+u=a) (right : d.r+v=b)
    (sat : ∀ i, Saturated A B (twisted (shearPhase e)) d.pts (T.filter (fun y => f y=i))) :
    SectionAt p q a b A B e d.pts T (family (verticalFamily d u v roots T f)) := by
  refine section_family _ (fun i => ⟨old,post i,left,right,sat i⟩)
    (fun i => ⟨Subset.rfl,filter_subset (fun y => f y=i) T⟩) ?_
  intro x hx y hy
  exact ⟨f y,⟨hx,mem_filter.mpr ⟨hy,rfl⟩⟩,fun _ h => (mem_filter.mp h.2).2.symm⟩

theorem row_section (old : ValidWing p q B d)
    (post : ∀ i, ValidWing p q A ⟨u,v,roots i,R.filter (fun x => f x=i)⟩)
    (left : u+d.l=a) (right : v+d.r=b)
    (sat : ∀ i, Saturated A B (twisted (shearPhase e)) (R.filter (fun x => f x=i)) d.pts) :
    SectionAt p q a b A B e R d.pts (family (horizontalFamily d u v roots R f)) := by
  refine section_family _ (fun i => ⟨post i,old,left,right,sat i⟩)
    (fun i => ⟨filter_subset (fun x => f x=i) R,Subset.rfl⟩) ?_
  intro x hx y hy
  exact ⟨f x,⟨mem_filter.mpr ⟨hx,rfl⟩,hy⟩,fun _ h => (mem_filter.mp h.1).2.symm⟩

end OrderFour.Process
