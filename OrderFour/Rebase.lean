import OrderFour.FourthCorner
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


variable {l n : ι} (hp : 2<p) (hq : 2<q)


open Changes
variable (g : OppositeBlocks t i) (red : t.Reduced) (pr : Primes p q)

omit [NeZero N] [NeZero p] [NeZero q] [Fintype ι] in
theorem step_sum {n l : ℕ} [NeZero n] (hp : l.Prime) (dv : l ∣ n) (u v : Fin l) :
    (u+v).val • (↑(n/l):ZMod n) =
      u.val • (↑(n/l):ZMod n)+v.val • (↑(n/l):ZMod n) := by
  rw [← add_smul,nsmul_eq_nsmul_iff_modEq,Small.step_order hp dv,Fin.val_add,Nat.ModEq,
    Nat.mod_mod]

omit [NeZero p] [NeZero q] [Fintype ι] in
theorem translate_key (base : t.key m=location t i u s) (v : Fin p) (z : Fin q) :
    location t m v z=location t i (u+v) (s+z) := by
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  have pd : p ∣ index p q j k := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have qd : q ∣ index p q j k := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  dsimp only [location] at base ⊢
  rw [base,step_sum t.hp pd,step_sum t.hq qd];abel

omit [NeZero N] [Fintype ι] in
theorem diagonal_shift {H : Fin p → Fin q → ℤ} (h : Diagonal H) (u : Fin p) (s : Fin q) :
    Diagonal (fun v w => H (u+v) (s+w)) := by
  obtain ⟨a,b,va,vb,val⟩ := h
  obtain ⟨x,y,e⟩ := va
  obtain ⟨z,w,d⟩ := vb
  exact ⟨fun v => a (u+v),fun v => b (s+v),
    ⟨x-u,y-u,by simpa only [add_sub_cancel] using e⟩,
    ⟨z-s,w-s,by simpa only [add_sub_cancel] using d⟩,
    fun v l => val _ _⟩

include g
theorem OppositeBlocks.base (red : t.Reduced) : g.H 0 0≠0 := by
  intro zero
  have m := g.scale 0 0
  rw [zero,mul_zero] at m
  exact g.data.positive red (by simpa [panel,orbit] using m)

theorem OppositeBlocks.at_label (red : t.Reduced) (nz : g.H u s≠0) :
    ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧ P m=P i := by
  have hit : panel t i g.x g.z u s≠0 := by
    rw [g.scale]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr (card_pos.mpr (t.partition.sat i).nt).ne') nz
  exact g.data.locate red g.fixed hit

theorem OppositeBlocks.shift (gm : sameGroup t.dep j k D m) (pos : t.key m=location t i u s)
    (same : P m=P i) : Nonempty (OppositeBlocks t m) := by
  have hit := g.data.at_same gm same
  have free : noWhole t m := by
    intro a ga l r h
    rw [translate_key pos] at h
    exact g.none a ga _ _ h
  have mass := (t.partition.sat m).size.trans (t.partition.sat i).size.symm
  rw [same] at mass
  have size := Nat.mul_left_cancel (card_pos.mpr (t.partition.sat i).nr) mass
  refine ⟨⟨g.x,g.z,hit,g.diff,fun e => g.proper (same.symm.trans e),free,
    hit.proper_support free g.diff,_,diagonal_shift g.diag u s,?_⟩⟩
  intro a b
  change t.coeff g.x g.z (location t m a b)=_
  rw [translate_key pos,size]
  exact g.scale _ _

end OrderFour.Advance
