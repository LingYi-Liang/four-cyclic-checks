import OrderFour.DigitOrder
import OrderFour.Support
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable [NeZero p] {π : ZMod N →+* ZMod (p^a)} {j : Fin a}

variable {ι : Type}  {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N}
variable {i k : ι}

def AtDepth (d : Depths p q a b P Q) (j : Fin a) (D : Finset (ZMod N)) (i : ι) :=
  d.l i = j.rev.val ∧ d.r i=b ∧ P i ⊆ D

/-- A group with just the first axis left. Reversing the parameters
also covers the case in which only the second axis remains. -/
structure Boundary (M q b : ℕ) (A B D : Finset (ZMod N)) (e : Bool)
    (P Q : ι → Finset (ZMod N)) (f : ι → ZMod N)
    (π : ZMod N →+* ZMod (p^a)) (j : Fin a) where
  hp : p.Prime
  cop : Nat.Coprime p q
  sp : Spectral A B
  eq : N=4*M
  size : M=p^a*q^b
  odd : Odd M
  two : B.card%4=2
  partition : Partition A B (twisted (shearPhase e)) P Q
  repr : ∀ i, f i ∈ Q i
  dep : Depths p q a b P Q
  level : ∀ i, j.rev.val+b ≤ dep.l i+dep.r i
  sub : D ⊆ A
  whole : WholeAt p q j.rev.val b A D

variable (t : Boundary M q b A B D e P Q f π j)

def Boundary.Reduced :=
  ∀ i, AtDepth t.dep j D i → P i=D → ∀ k, AtDepth t.dep j D k → P k=D →
    label p j.val f i=label p j.val f k → i=k

include t

omit [NeZero p] in
theorem Boundary.div : p^a ∣ N := by
  rw [t.eq,t.size]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dvd_rfl _) _

omit [NeZero p] in
theorem Boundary.parent (hx : x ∈ D) (hz : z ∈ D) :
    Same p j.rev.val x z ∧ Same q b x z :=
  (t.whole x hx z (t.sub hz)).mp hz


omit [NeZero p] in
theorem Boundary.divisor (g : AtDepth t.dep j D i)
    (hx : x ∈ D) (hz : z ∈ D) (hy : y ∈ Q i) (hw : w ∈ Q i) :
    (↑M:ZMod N) ∣ (x-z)*(y-w) :=
  rectangle_divisor t.dep t.cop t.size ((t.parent hx hz).1.before g.1.le)
    ((t.parent hx hz).2.before g.2.1.le) hy hw

omit [NeZero p] in
theorem Boundary.shape (i : ι) (g : AtDepth t.dep j D i) : (P i).card%2=1 ∨ P i=D :=
  Advance.shape t.sp t.eq t.odd (t.partition.sat i) g.2.2 t.sub
    (fun _ hx _ hz _ hy _ hw => t.divisor g hx hz hy hw) t.two

theorem Boundary.rel (dx : x ∈ D) (_dz : z ∈ D)
    (ne : digitsOf π x j.rev.val ≠ digitsOf π z j.rev.val) (hx : x ∈ P i) (hz : z ∈ P i) :
    AtDepth t.dep j D i := by
  have small := detects π j.rev t.div ne (t.dep.rp _ _ hx _ hz)
  have le := t.level i
  have bl := t.dep.right i
  have a : t.dep.l i=j.rev.val := by omega
  have b' : t.dep.r i=b := by omega
  refine ⟨a,b',?_⟩
  intro y hy
  apply (t.whole x dx y ((t.partition.sat i).rows hy)).mpr
  exact ⟨(t.dep.rp _ _ hx _ hy).before a.ge,(t.dep.rq _ _ hx _ hy).before b'.ge⟩

omit [NeZero p] in
theorem Boundary.same_col (gi : AtDepth t.dep j D i) (hy : y ∈ Q i) (hw : w ∈ Q i) :
    Same p (j.val+1) y w := by
  have c := t.dep.cp i y hy w hw
  rwa [gi.1,show a-j.rev.val=j.val+1 by rw [Fin.val_rev];omega] at c

omit [NeZero p] in
theorem Boundary.address (gi : AtDepth t.dep j D i) (hy : y ∈ Q i) :
    addr p j.val y=label p j.val f i := by
  rw [addr,label,ZMod.natCast_eq_natCast_iff]
  exact residue ((pow_dvd_pow p j.isLt).trans t.div) (t.same_col gi hy (t.repr i))

omit [NeZero p] in
theorem Boundary.signs (gi : AtDepth t.dep j D i) :
    RankOne (vertical M e) (P i) (Q i) := by
  apply (rank_iff t.eq t.odd e ?_).mp (t.partition.sat i).rank
  intro x hx z hz y hy w hw
  obtain ⟨l,r⟩ := t.parent (gi.2.2 hx) (gi.2.2 hz)
  rw [t.size,Nat.cast_mul]
  apply ((t.cop.pow a b).cast (R:=ZMod N)).mul_dvd
  · rw [Nat.cast_pow]; exact l.product (t.same_col gi hy hw) (by rw [Fin.val_rev];omega)
  · rw [Nat.cast_pow]; exact dvd_mul_of_dvd_left r _

theorem Boundary.odd_label (gi : AtDepth t.dep j D i) (isOdd : (P i).card%2=1)
    (z : ZMod N) (hz : z ∈ B)
    (k : addr p j.val z=label p j.val f i) : z ∈ Q i := by
  have m : Same p (j.val+1) z (f i) := by
    rw [addr,label,ZMod.natCast_eq_natCast_iff] at k
    exact same_from_digits π j.isLt (from_mod (((cast_residue π _ j.isLt z).symm.trans k).trans
      (cast_residue π _ j.isLt (f i))))
  have cop : IsCoprime ((↑(p^a:ℕ)):ZMod N) ((↑(q^b:ℕ)):ZMod N) :=
    (t.cop.pow a b).cast
  by_contra no
  have zero := (t.partition.sat i).outside (deformed t.sp t.eq e) (t.repr i) hz no
  have even := sign_even (sign_on_prefix t.eq t.odd e (t.partition.sat i).nr
      (u:=z) (v:=f i) (by
        intro x hx y hy
        obtain ⟨l,r⟩ := t.parent (gi.2.2 hx) (gi.2.2 hy)
        rw [t.size,Nat.cast_mul]
        apply cop.mul_dvd
        · rw [Nat.cast_pow];exact l.product m (by rw [Fin.val_rev];omega)
        · rw [Nat.cast_pow];exact dvd_mul_of_dvd_left r _)) zero
  omega

end OrderFour.Advance
