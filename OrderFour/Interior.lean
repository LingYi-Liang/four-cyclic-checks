import OrderFour.TwoOrders
import OrderFour.Support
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

abbrev index (p q : ℕ) (j : Fin a) (k : Fin b) := p^(j.val+1)*q^(k.val+1)

def sameGroup (d : Depths p q a b P Q) (j : Fin a) (k : Fin b)
    (D : Finset (ZMod N)) (i : ι) :=
  d.l i=j.rev.val ∧ d.r i=k.rev.val ∧ P i ⊆ D

structure Interior (M : ℕ) (A B D : Finset (ZMod N)) (e : Bool)
    (P Q : ι → Finset (ZMod N)) (f : ι → ZMod N)
    (π : ZMod N →+* ZMod (p^a)) (ρ : ZMod N →+* ZMod (q^b)) (j : Fin a) (k : Fin b) where
  hp : p.Prime
  hq : q.Prime
  cop : Nat.Coprime p q
  sp : Spectral A B
  eq : N=4*M
  size : M=p^a*q^b
  odd : Odd M
  two : B.card%4=2
  partition : Partition A B (twisted (shearPhase e)) P Q
  repr : ∀ i, f i ∈ Q i
  dep : Depths p q a b P Q
  level : ∀ i, j.rev.val+k.rev.val ≤ dep.l i+dep.r i
  sub : D ⊆ A
  whole : WholeAt p q j.rev.val k.rev.val A D

variable (t : Interior M A B D e P Q f π ρ j k)

def Interior.key (_t : Interior M A B D e P Q f π ρ j k) (i : ι) : ZMod (index p q j k) := (f i).val

def Interior.Reduced :=
  ∀ i, sameGroup t.dep j k D i → P i=D →
    ∀ m, sameGroup t.dep j k D m → P m=D → t.key i=t.key m → i=m

include t
omit [NeZero p] [NeZero q] in
theorem Interior.first : p^a ∣ N := by
  rw [t.eq,t.size];exact dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _

omit [NeZero p] [NeZero q] in
theorem Interior.second : q^b ∣ N := by
  rw [t.eq,t.size];exact dvd_mul_of_dvd_right (Nat.dvd_mul_left _ _) _

omit [NeZero p] [NeZero q] in
theorem Interior.parent (hx : x ∈ D) (hz : z ∈ D) :
    Same p j.rev.val x z ∧ Same q k.rev.val x z := (t.whole _ hx _ (t.sub hz)).mp hz

theorem Interior.order (hx : x ∈ D) (hz : z ∈ D)
    (l : digitsOf π x j.rev.val≠digitsOf π z j.rev.val)
    (r : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val) :
    addOrderOf (4 • (x-z))=index p q j k :=
  two_orders t.hp t.hq t.cop (t.eq.trans (congrArg (4*·) t.size))
    (t.parent hx hz).1 (t.parent hx hz).2 l r


omit [NeZero p] [NeZero q] in
theorem Interior.divisor (g : sameGroup t.dep j k D i)
    (hx : x ∈ D) (hz : z ∈ D) (hy : y ∈ Q i) (hw : w ∈ Q i) :
    (↑M:ZMod N) ∣ (x-z)*(y-w) :=
  rectangle_divisor t.dep t.cop t.size ((t.parent hx hz).1.before g.1.le)
    ((t.parent hx hz).2.before g.2.1.le) hy hw

omit [NeZero p] [NeZero q] in
theorem Interior.shape (i : ι) (g : sameGroup t.dep j k D i) : (P i).card%2=1 ∨ P i=D :=
  Advance.shape t.sp t.eq t.odd (t.partition.sat i) g.2.2 t.sub
    (fun _ hx _ hz _ hy _ hw => t.divisor g hx hz hy hw) t.two

theorem Interior.rel (dx : x ∈ D)
    (l : digitsOf π x j.rev.val≠digitsOf π z j.rev.val)
    (r : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val)
    (hx : x ∈ P i) (hz : z ∈ P i) : sameGroup t.dep j k D i := by
  have a := detects π j.rev t.first l (t.dep.rp _ _ hx _ hz)
  have b := detects ρ k.rev t.second r (t.dep.rq _ _ hx _ hz)
  have lv := t.level i
  have le : t.dep.l i=j.rev.val := by omega
  have re : t.dep.r i=k.rev.val := by omega
  refine ⟨le,re,fun y hy => (t.whole x dx y ((t.partition.sat i).rows hy)).mpr ?_⟩
  exact ⟨(t.dep.rp _ _ hx _ hy).before le.ge,(t.dep.rq _ _ hx _ hy).before re.ge⟩

omit [NeZero p] [NeZero q] in
theorem Interior.address (gi : sameGroup t.dep j k D i) (hy : y ∈ Q i) :
    (y.val : ZMod (index p q j k))=t.key i := by
  rw [Interior.key,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd]
  have p0 := t.dep.cp i y hy _ (t.repr i)
  have q0 := t.dep.cq i y hy _ (t.repr i)
  rw [gi.1,show a-j.rev.val=j.val+1 by rw [Fin.val_rev];omega] at p0
  rw [gi.2.1,show b-k.rev.val=k.val+1 by rw [Fin.val_rev];omega] at q0
  rw [index,Nat.cast_mul]
  apply ((t.cop.pow (j.val+1) (k.val+1)).cast (R:=ℤ)).mul_dvd
  · exact (residue ((pow_dvd_pow p j.isLt).trans t.first) p0).dvd
  · exact (residue ((pow_dvd_pow q k.isLt).trans t.second) q0).dvd

end OrderFour.Advance
