import OrderFour.NeighbourSign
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



omit [NeZero N] [NeZero p] [NeZero q] [Fintype ι] in
theorem common_base {s n : ℕ} [NeZero n] (dv : s ∣ n) {u v : Fin s} {L : ZMod n}
    (hx : (x.val:ZMod n)=L+u.val • (↑(n/s):ZMod n) ∨
      (x.val:ZMod n)=L+v.val • (↑(n/s):ZMod n))
    (hz : (z.val:ZMod n)=L+u.val • (↑(n/s):ZMod n) ∨
      (z.val:ZMod n)=L+v.val • (↑(n/s):ZMod n)) :
    x.val ≡ z.val [MOD n/s] := by
  have aux (y : ZMod N) (h : (y.val:ZMod n)=L+u.val • (↑(n/s):ZMod n) ∨
      (y.val:ZMod n)=L+v.val • (↑(n/s):ZMod n)) : y.val ≡ L.val [MOD n/s] :=
    h.elim (orbit_low dvd_rfl dv u) (orbit_low dvd_rfl dv v)
  exact (aux _ hx).trans (aux _ hz).symm

omit [NeZero p] [NeZero q] [Fintype ι] in
theorem horizontal_div {c d : ℕ} (co : Nat.Coprime p q) (size : M=p^a*q^b)
    (rowP : Same p (a-c) x z) (rowQ : Same q (b-d) x z)
    (hy : y.val ≡ w.val [MOD p^c*q^d]) :
    (↑M : ZMod N) ∣ (x-z)*(y-w) := by
  rw [size,Nat.cast_mul]
  apply ((co.pow _ _).cast (R:=ZMod N)).mul_dvd
  · rw [Nat.cast_pow]
    exact rowP.product (shared (hy.of_dvd (Nat.dvd_mul_right _ _))) (by omega)
  · rw [Nat.cast_pow]
    exact rowQ.product (shared (hy.of_dvd (Nat.dvd_mul_left _ _))) (by omega)

omit [Fintype ι] [NeZero q] in
theorem one_deeper (π : ZMod N →+* ZMod (p^a)) (j : Fin a)
    (dv : p^a ∣ N) (same : Same p j.rev.val x z)
    (digit : digitsOf π x j.rev.val=digitsOf π z j.rev.val) :
    Same p (a-j.val) x z := by
  have l := common_prefix π dv j.rev.isLt.le same
  rw [show a-j.val=j.rev.val+1 by rw [Fin.val_rev];omega]
  exact same_from_digits π j.rev.isLt (show prefixOf (digitsOf π x) (j.rev.val+1) =
    prefixOf (digitsOf π z) (j.rev.val+1) by rw [prefixOf,prefixOf,digit,l])

variable {t} (v : Witness t i x z)
include v

theorem Witness.below_p (red : t.Reduced) (fixed : uniformSupport t i)
    (sub : R ⊆ P i) (same : ∀ a ∈ R, ∀ b ∈ R,
      digitsOf π a j.rev.val=digitsOf π b j.rev.val)
    {u u' : Fin p} {s : Fin q} (ne : u≠u')
    (nz : panel t i x z u s≠0) (eq : panel t i x z u s=panel t i x z u' s) :
    2*R.card<(P i).card := by
  let n := index p q j k
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  have pn : p ∣ n := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have diff : location t i u s≠location t i u' s := by
    intro e
    exact ne (orbit_ne t.hp pn (t.key i) (add_right_cancel e))
  apply v.limited red fixed sub nz eq diff
  intro a ha b hb y w hy hw
  have addr : y.val ≡ w.val [MOD n/p] := by
    unfold location at hy hw
    have changeOrder (u : Fin p) : t.key i + u.val • (↑(n/p) : ZMod n) + s.val • (↑(n/q) : ZMod n) =
        t.key i + s.val • (↑(n/q) : ZMod n) + u.val • (↑(n/p) : ZMod n) := add_right_comm _ _ _
    dsimp only at hy hw
    rw [changeOrder u,changeOrder u'] at hy hw
    exact common_base pn hy hw
  have div : n/p=p^j.val*q^(k.val+1) := by
    unfold n index;rw [pow_succ' p,mul_assoc,Nat.mul_div_cancel_left _ t.hp.pos]
  rw [div] at addr
  obtain ⟨rp,rq⟩ := t.parent (v.group.2.2 (sub ha)) (v.group.2.2 (sub hb))
  exact horizontal_div t.cop t.size (one_deeper π j t.first rp (same a ha b hb))
    (rq.before (by rw [Fin.val_rev])) addr

theorem Witness.below_q (red : t.Reduced) (fixed : uniformSupport t i)
    (sub : R ⊆ P i) (same : ∀ a ∈ R, ∀ b ∈ R,
      digitsOf ρ a k.rev.val=digitsOf ρ b k.rev.val)
    {s s' : Fin q} {u : Fin p} (ne : s≠s')
    (nz : panel t i x z u s≠0) (eq : panel t i x z u s=panel t i x z u s') :
    2*R.card<(P i).card := by
  let n := index p q j k
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  have qn : q ∣ n := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have diff : location t i u s≠location t i u s' := by
    intro e
    exact ne (orbit_ne t.hq qn _ e)
  apply v.limited red fixed sub nz eq diff
  intro a ha b hb y w hy hw
  have addr : y.val ≡ w.val [MOD n/q] := common_base qn hy hw
  have div : n/q=p^(j.val+1)*q^k.val := by
    unfold n index;rw [pow_succ q,← mul_assoc,Nat.mul_div_cancel _ t.hq.pos]
  rw [div] at addr
  obtain ⟨rp,rq⟩ := t.parent (v.group.2.2 (sub ha)) (v.group.2.2 (sub hb))
  exact horizontal_div t.cop t.size (rp.before (by rw [Fin.val_rev]))
    (one_deeper ρ k t.second rq (same a ha b hb)) addr

end OrderFour.Advance
