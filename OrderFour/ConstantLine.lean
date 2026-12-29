import OrderFour.TwoRows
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
variable [Fintype ι]


variable {t} (v : Witness t i x z)
include v

theorem Witness.positive (red : t.Reduced) : t.coeff x z (t.key i)≠0 := by
  intro zero
  have h := v.pos red
  have pos := card_pos.mpr (t.partition.sat i).nt
  rw [zero,abs_zero] at h
  omega

theorem Witness.marks {s : ℕ} [NeZero s] (red : t.Reduced)
    (line : ∀ u : Fin s, t.coeff x z (t.key i + u.val •
      (↑(index p q j k/s) : ZMod (index p q j k)))=t.coeff x z (t.key i)) :
    ∀ u : Fin s, ∃ m, P m=P i ∧ Q m ⊆ matchedSet t i x z ∧ (u=0 → m=i) ∧
      (∀ y ∈ Q m, (y.val:ZMod (index p q j k))=t.key i+
        u.val • (↑(index p q j k/s):ZMod (index p q j k))) := by
  intro u
  obtain ⟨m,g,eq,sub,_⟩ := v.find red ((line u).trans_ne (v.positive red))
  have wh := v.copy red m g sub (by rw [eq];exact line u)
  refine ⟨m,wh.1,wh.2,?_,fun _ hy => (t.address g hy).trans eq⟩
  intro hu
  have same : t.key m=t.key i := by simpa [hu] using eq
  exact t.separate red g v.group same (sub v.hx) v.hx

def panel (t : Interior M A B D e P Q f π ρ j k) (i : ι) (x z : ZMod N) :=
  let n := index p q j k
  orbit p q (t.coeff x z) (↑(n/p)) (↑(n/q)) (t.key i)

theorem Witness.additive : Additive (panel t i x z) :=
  t.additive (v.group.2.2 v.hx) (v.group.2.2 v.hz) v.l v.r (t.key i)

theorem Witness.line (red : t.Reduced) (par : Parallel (panel t i x z)) :
    Move M A B D e P Q i π ρ j k := by
  let n := index p q j k
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  right;right
  rcases par with l|r
  · have ray (u : Fin p) :
        t.coeff x z (t.key i+u.val • (↑(n/p) : ZMod n))=t.coeff x z (t.key i) := by
      simpa only [panel,orbit,n,Fin.val_zero,zero_smul,add_zero] using l u 0 0
    left
    refine local_line (m:=k.val+1) t.hp t.cop (n:=n) rfl π v.group.2.2 ?_ ?_
      t.repr t.partition.sat (v.marks red ray) v.compatible
    · exact fun _ hy _ hz => common_prefix π t.first j.rev.isLt.le
        (t.parent (v.group.2.2 hy) (v.group.2.2 hz)).1
    · exact fun _ hy _ hz => (t.parent (v.group.2.2 hy) (v.group.2.2 hz)).2.before
        (by rw [Fin.val_rev])
  · have ray (u : Fin q) :
        t.coeff x z (t.key i+u.val • (↑(n/q) : ZMod n))=t.coeff x z (t.key i) := by
      simpa only [panel,orbit,n,Fin.val_zero,zero_smul,add_zero] using r 0 u 0
    right
    refine local_line (m:=j.val+1) t.hq t.cop.symm (n:=n) (mul_comm _ _) ρ v.group.2.2 ?_ ?_
      t.repr t.partition.sat (v.marks red ray) v.compatible
    · exact fun _ hy _ hz => common_prefix ρ t.second k.rev.isLt.le
        (t.parent (v.group.2.2 hy) (v.group.2.2 hz)).2
    · exact fun _ hy _ hz => (t.parent (v.group.2.2 hy) (v.group.2.2 hz)).1.before
        (by rw [Fin.val_rev])

end OrderFour.Advance
