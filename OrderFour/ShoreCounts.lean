import OrderFour.PeakUnion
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

abbrev primary (π : ZMod N →+* ZMod (p^a)) (j : Fin a) :=
  fun x => digitsOf π x j.rev.val

def Measured (M : ℕ) (e : Bool) (R T : Finset (ZMod N)) (y : ZMod N)
    (d : ZMod N → Fin p) :=
  ∀ w ∈ T, EqualCounts R d (score e M y w)

omit [Fintype ι] [NeZero q] [NeZero p] [NeZero N] in
theorem Aligned.swapped {r : ℕ} (h : Aligned M q b r D π j y w) :
    Aligned M q b r D π j w y :=
  {h with left := h.left.symm, right := h.right.symm, change := fun m => h.change m.symm}

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem Measured.equal {d : ZMod N → Fin p} (b : Measured M e R T y d)
    (eq : N=4*M) (same : colour eq y ∈ palette eq T) : Balanced R d := by
  obtain ⟨z,hz,h⟩ := mem_image.mp same
  exact equal_plain (b z hz) one_ne_zero (fun _ _ => same_label_score eq e h.symm _)

include a0

omit [Fintype ι] in
theorem OpenCorner.test_p (l0 : StateAt t i l v s)
    (small : R ⊆ D) (sat : Saturated A B (twisted (shearPhase e)) R (Q m)) :
    Measured M e R (Q m) (f l) (primary π j) := by
  intro y hy
  have ey := (t.address a0.group hy).trans a0.key
  have h := t.near_p small (y:=f l) (w:=y) l0.2.2 ey a0.ne_p
  have out : f l ∉ Q m := by
    intro bad
    have same := t.dep.cp m _ bad _ hy
    rw [a0.group.1,show a-j.rev.val=j.val+1 by rw [Fin.val_rev];omega] at same
    exact h.change same
  exact h.uniform sat.nr (sat.outside (deformed t.sp t.eq e) hy ((t.partition.sat l).cols (t.repr _)) out)

omit [Fintype ι] in
theorem OpenCorner.test_q (n0 : StateAt t i n u w')
    (small : R ⊆ D) (sat : Saturated A B (twisted (shearPhase e)) R (Q m)) :
    Measured M e R (Q m) (f n) (primary ρ k) := by
  intro y hy
  have ey := (t.address a0.group hy).trans a0.key
  have h := t.near_q small (y:=f n) (w:=y) n0.2.2 ey a0.ne_q
  have out : f n ∉ Q m := by
    intro bad
    have same := t.dep.cq m _ bad _ hy
    rw [a0.group.2.1,show b-k.rev.val=k.val+1 by rw [Fin.val_rev];omega] at same
    exact h.change same
  exact h.uniform sat.nr (sat.outside (deformed t.sp t.eq e) hy ((t.partition.sat n).cols (t.repr _)) out)

omit [Fintype ι] in
theorem OpenCorner.whole_p (l0 : StateAt t i l v s) :
    Measured M e D (Q m) (f l) (primary π j) := by
  intro y hy
  have ey := (t.address a0.group hy).trans a0.key
  have h := t.near_p (Subset.refl D) (y:=y) (w:=f l) ey l0.2.2 a0.ne_p.symm
  have sat := t.partition.sat l
  rw [l0.2.1] at sat
  have out : y ∉ Q l := by
    intro bad
    have same := t.dep.cp l _ bad _ (t.repr l)
    rw [l0.1.1,show a-j.rev.val=j.val+1 by rw [Fin.val_rev];omega] at same
    exact h.change same
  have val := h.uniform sat.nr (sat.outside (deformed t.sp t.eq e) (t.repr l)
    ((t.partition.sat m).cols hy) out)
  rw [show score e M (f l) y=(fun x => colourSign M e x y * colourSign M e x (f l)) from
    funext fun _ => mul_comm _ _]
  exact val

omit [Fintype ι] in
theorem OpenCorner.whole_q (n0 : StateAt t i n u w') :
    Measured M e D (Q m) (f n) (primary ρ k) := by
  intro y hy
  have ey := (t.address a0.group hy).trans a0.key
  have h := t.near_q (Subset.refl D) (y:=y) (w:=f n) ey n0.2.2 a0.ne_q.symm
  have sat := t.partition.sat n
  rw [n0.2.1] at sat
  have out : y ∉ Q n := by
    intro bad
    have same := t.dep.cq n _ bad _ (t.repr n)
    rw [n0.1.2.1,show b-k.rev.val=k.val+1 by rw [Fin.val_rev];omega] at same
    exact h.change same
  have val := h.uniform sat.nr (sat.outside (deformed t.sp t.eq e) (t.repr n)
    ((t.partition.sat m).cols hy) out)
  rw [show score e M (f n) y=(fun x => colourSign M e x y * colourSign M e x (f n)) from
    funext fun _ => mul_comm _ _]
  exact val

end OrderFour.Advance
