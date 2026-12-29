import OrderFour.PhysicalRelease
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

open Rect Contrast
variable {N M p a b : ℕ} [NeZero N] {A B : Finset (ZMod N)} {d : ZMod N}


variable {n : ℕ} [NeZero n]

variable {D V : Finset (ZMod N)} {eq : N=4*M}
variable {w : Fin 3} {c : Fin 4}




variable {X Y : Type*}

def LastForward (eq : N=4*M) (A B : Finset (ZMod N)) (b : Columns) :=
  ∃ x ∈ A, ∃ z ∈ A, x≠z ∧ (colour eq (x-z)=1 ∨ colour eq (x-z)=3) ∧
    ∃ l, period (x-z)=3^l ∧ ∃ key : Fin 3 → ZMod (period (x-z)),
      (∀ i j, (3:ℕ) • (key i-key j)=0) ∧
      ∀ i, population eq B (key i)=b i

def LastReturn (q : ℕ) (A B : Finset (ZMod N)) (count : ℤ) :=
  ∃ x ∈ A, ∃ z ∈ A, x≠z ∧
    ∃ l, period (x-z)=q^l ∧ ∃ u v : ZMod (period (x-z)), q • (v-u)=0 ∧
      count=rawCount B u - rawCount B v

omit [NeZero n] in
theorem LastForward.constant {b : Columns} (m : LastForward eq A B b)
    (sp : Spectral A B) (odd : Odd M) (i j) : E b i=E b j := by
  obtain ⟨x,hx,z,hz,ne,c,l,ord,key,law,count⟩ := m
  have : NeZero (period (x-z)) := ⟨(addOrderOf_pos _).ne'⟩
  have h := constant_on_line eq odd (sp.symm.2.2 _ hx _ hz ne) rfl (by decide : Nat.Prime 3)
    ord false _ _ (law j i)
  rw [tally_signed,tally_signed,count,count] at h
  rcases c with e|e
  · rwa [e,(component_vectors _).1,(component_vectors _).1] at h
  · rwa [e,(component_vectors _).2.2.2.1,(component_vectors _).2.2.2.1] at h

omit [NeZero n] in
theorem LastReturn.even {count : ℤ} (m : LastReturn q A B count)
    (sp : Spectral A B) (hq : q.Prime) (eq : N=4*M) (odd : Odd M) : count%2=0 := by
  obtain ⟨x,hx,z,hz,ne,l,ord,u,v,law,rfl⟩ := m
  have : NeZero (period (x-z)) := ⟨(addOrderOf_pos _).ne'⟩
  have e (b : Bool) := constant_on_line eq odd (sp.symm.2.2 _ hx _ hz ne) rfl hq ord b u v law
  have t : ((rawCount B u-rawCount B v:ℤ):ZMod 2)=0 := by
    rw [Int.cast_sub,parity_cell B (x-z) u eq,parity_cell B (x-z) v eq,e false,e true,sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at t
  omega

def BranchCounts (q : ℕ) (A B : Finset (ZMod N)) (count : Fin 3 → ℤ) :=
  ∃ x ∈ A, ∃ z ∈ A, x≠z ∧
    ∃ g : Face 3 q (period (x-z)) (Fin 3) Bool, ∀ i,
      count i=rawCount B (g.cell i false)-rawCount B (g.cell i true)

def ChildMass (q : ℕ) (eq : N=4*M) (A B : Finset (ZMod N)) (mass : Fin 3 → ℤ) :=
  ∃ x ∈ B, ∃ z ∈ B, x≠z ∧ (colour eq (x-z)=1 ∨ colour eq (x-z)=3) ∧
    ∃ g : Face 3 q (period (x-z)) (Fin 3) Bool, ∀ i,
      let d := fun j => population eq A (g.cell i j) 0-population eq A (g.cell i j) 2
      mass i=d false-d true

omit [NeZero n] in
theorem BranchCounts.parity {count} (m : BranchCounts q A B count)
    (sp : Spectral A B) (hq : q.Prime) (eq : N=4*M) (odd : Odd M) (i : Fin 3) :
    count i%2=count 0%2 := by
  obtain ⟨x,hx,z,hz,ne,g,law⟩ := m
  have : NeZero (period (x-z)) := ⟨(addOrderOf_pos _).ne'⟩
  rw [law,law]
  exact g.parity (by decide) hq odd (sp.symm.2.2 _ hx _ hz ne) rfl eq i 0 false true

omit [NeZero n] in
theorem ChildMass.equal {mass} (m : ChildMass q eq A B mass)
    (sp : Spectral A B) (hq : q.Prime) (odd : Odd M) (i j : Fin 3) : mass i=mass j := by
  obtain ⟨x,hx,z,hz,ne,c,g,law⟩ := m
  have : NeZero (period (x-z)) := ⟨(addOrderOf_pos _).ne'⟩
  have m := g.real_odd (eq:=eq) (f:=fun i j => population eq A (g.cell i j)) (by decide)
    hq odd (sp.2.2 _ hx _ hz ne) rfl (fun _ _ => rfl) c
  rw [law,law]
  exact two_columns m false true i j

end OrderFour.Ternary
