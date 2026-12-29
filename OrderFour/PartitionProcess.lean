import OrderFour.FinalDepth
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


def firstAxis (h : Primes p q) : Cyclic p q a b →+* ZMod (p^a) :=
  (RingHom.snd _ _).comp ((RingHom.fst _ _).comp (h.coords a b).toRingHom)
def secondAxis (h : Primes p q) : Cyclic p q a b →+* ZMod (q^b) :=
  (RingHom.snd _ _).comp (h.coords a b).toRingHom

variable (env : Setting p q a b (p^a*q^b) A B)
    (l : Least (p^a*q^b) A B e π ρ S)
    (col : Admissible (Nat.mul_assoc 4 (p^a) (q^b)) S)

include env l col h in
theorem Least.endpoints : S=mirror (origin p q a b B A) := by
  unfold origin mirror
  rw [family_exchange]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y,m⟩ := l.terminal_cell h env col ⟨x,hx⟩
    exact mem_family.mpr ⟨y,m.symm⟩
  intro i hi
  obtain ⟨x,rfl⟩ := mem_family.mp hi
  obtain ⟨y,hy⟩ := env.sp.symm.1
  obtain ⟨k,⟨hk,m,_⟩,_⟩ := l.stage.cover _ x.property _ hy
  obtain ⟨z,t⟩ := l.terminal_cell h env col ⟨k,hk⟩
  change k=(beginAt p q a b B A z).turn at t
  rw [t] at m
  have same : x=z := Subtype.ext (mem_singleton.mp m)
  rw [same];rw [t] at hk;exact hk

/-- The unlabelled partition process in Proposition 2.1.
The permitted actions are exactly the two skips, the two complete
lines, the binary split and the restoration. -/
def ProcessExists (h : Primes p q) (A B : Finset (Cyclic p q a b)) (e : Bool) :=
  Journey (p^a*q^b) A B e (firstAxis h) (secondAxis h)
    (origin p q a b A B) (mirror (origin p q a b B A))

theorem partition_process (sp : Spectral A B) (two : B.card%4=2) (e : Bool) :
    ProcessExists h A B e := by
  have set0 := cyclic_setting h sp two
  obtain ⟨S,path,low,good⟩ := set0.finish (firstAxis h) (secondAxis h) e
  rw [low.endpoints h set0 good] at path
  exact path

theorem both_directions (sp : Spectral A B) (two : B.card%4=2) (e : Bool) :
    ProcessExists h A B e ∧ ProcessExists h B A e := by
  have set0 := cyclic_setting h sp two
  have done := partition_process h sp two e
  refine ⟨done,?_⟩
  unfold ProcessExists at done ⊢
  have rev := done.reverse set0 (set0.start e)
  rw [mirror_twice] at rev
  exact rev

end OrderFour.Process
