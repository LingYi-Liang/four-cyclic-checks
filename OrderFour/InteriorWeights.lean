import OrderFour.InteriorSplit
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
include t

def Interior.coeff (_t : Interior M A B D e P Q f π ρ j k) (x z : ZMod N) : ZMod (index p q j k) → ℤ :=
  groupWeight (Rect.weight M e P Q f x z) (fun i => (f i).val)

theorem Interior.additive (hx : x ∈ D) (hz : z ∈ D)
    (l : digitsOf π x j.rev.val≠digitsOf π z j.rev.val)
    (r : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val)
    (L : ZMod (index p q j k)) :
    let n := index p q j k
    Additive (orbit p q (t.coeff x z) (↑(n/p)) (↑(n/q)) L) := by
  have : NeZero (index p q j k) := ⟨mul_ne_zero (pow_ne_zero _ t.hp.ne_zero)
    (pow_ne_zero _ t.hq.ne_zero)⟩
  have ne : x≠z := fun h => l (by rw [h])
  have rule : Square (t.coeff x z) (↑(index p q j k/p)) (↑(index p q j k/q)) :=
    local_rectangle t.sp t.eq t.odd t.partition f t.repr (t.sub hx) (t.sub hz) ne
      t.hp t.hq (a:=j.val+1) (b:=k.val+1) (by omega) (by omega) (t.order hx hz l r) rfl
  exact rule.all L

theorem Interior.single (red : t.Reduced) (hx : x ∈ D)
    (l : digitsOf π x j.rev.val≠digitsOf π z j.rev.val)
    (r : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val)
    (gi : sameGroup t.dep j k D i) (mx : x ∈ P i) :
    t.coeff x z (t.key i)=Rect.weight M e P Q f x z i := by
  unfold Interior.coeff groupWeight
  refine sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,rfl⟩) ?_
  intro m hm ne
  apply if_neg
  intro u
  have gm := t.rel hx l r u.1 u.2
  exact ne (t.separate red gm gi (mem_filter.mp hm).2 u.1 mx)

theorem Interior.absent (hx : x ∈ D)
    (l : digitsOf π x j.rev.val≠digitsOf π z j.rev.val)
    (r : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val) (L : ZMod (index p q j k))
    (miss : ∀ i, sameGroup t.dep j k D i → t.key i=L → x ∈ P i → z ∉ P i) :
    t.coeff x z L=0 := by
  unfold Interior.coeff groupWeight
  exact sum_eq_zero fun i hi => if_neg (fun u => miss i (t.rel hx l r u.1 u.2)
    (mem_filter.mp hi).2 u.1 u.2)

theorem Interior.shape_at (red : t.Reduced) (even : 2 ∣ D.card)
    (hx : x ∈ D) (hz : z ∈ D)
    (l : digitsOf π x j.rev.val≠digitsOf π z j.rev.val)
    (r : digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val)
    (L : ZMod (index p q j k)) :
    let n := index p q j k
    ∃ R : Fin p → Bool, ∃ T : Fin q → Bool,
      ∀ (i : Fin p) (w : Fin q), fullAt D P f (L+i.val • (↑(n/p) : ZMod n)+
        w.val • (↑(n/q) : ZMod n)) ↔ R i=T w := by
  have ne : x≠z := fun h => l (by rw [h])
  have full (i : ι) (eq : P i=D) :=
    t.rel hx l r (show x ∈ P i by rw [eq];exact hx) (show z ∈ P i by rw [eq];exact hz)
  exact pattern t.sp t.eq t.odd t.two t.partition t.repr t.sub even hx hz ne
    t.hp t.hq (a:=j.val+1) (b:=k.val+1) (by omega) (by omega) (t.order hx hz l r) rfl
    (fun _ a b => t.shape _ (t.rel hx l r a b))
    (fun i hi m hm => red i (full i hi) hi m (full m hm) hm) L

end OrderFour.Advance
