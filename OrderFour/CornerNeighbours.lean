import OrderFour.CornerCount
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



variable {t} {H : Fin p → Fin q → ℤ}

variable (v : Witness t i x z) (red : t.Reduced) (full : P i=D) {c : ZMod 4}

variable (diag : Diagonal H)
    (scale : ∀ u s, panel t i x z u s=((Q i).card:ℤ)*H u s)

omit [Fintype ι] [NeZero p] [NeZero q] [NeZero N] in
theorem opposite_lines {u : Fin p} {s : Fin q} (diag : Diagonal H) :
    (∃ a, H a s≠0) ∧ ∃ b, H u b≠0 := by
  obtain ⟨l,r,lv,rv,eq⟩ := diag
  obtain ⟨a,ha⟩ := onto_bool lv (r s)
  obtain ⟨b,hb⟩ := onto_bool rv (l u)
  exact ⟨⟨a,by rw [eq,if_pos ha];split <;> norm_num⟩,
    ⟨b,by rw [eq,if_pos hb.symm];split <;> norm_num⟩⟩

include v red full scale in
theorem Witness.at_full (u : Fin p) (s : Fin q) (nz : H u s≠0) :
    ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s ∧ P m=D := by
  obtain ⟨m,gm,eq,mx⟩ := v.locate red (full_support full) (u:=u) (w:=s) (by
    rw [scale]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr (card_pos.mpr (t.partition.sat i).nt).ne') nz)
  exact ⟨m,gm,eq,mx.trans full⟩

include v red full diag scale in
theorem Witness.adjacent (gm : sameGroup t.dep j k D m) {u : Fin p} {s : Fin q}
    (pos : t.key m=location t i u s) (y : ZMod N) (hy : y ∈ Q m) :
    NeighbourAt p q (a-t.dep.l m-1) (b-t.dep.r m) P Q D y ∧
    NeighbourAt p q (a-t.dep.l m) (b-t.dep.r m-1) P Q D y := by
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  have me := (t.address gm hy).trans pos
  let n := index p q j k
  obtain ⟨⟨u',lu⟩,⟨s',ls⟩⟩ := opposite_lines (u:=u) (s:=s) diag
  rw [gm.1,gm.2.1,show a-j.rev.val=j.val+1 by rw [Fin.val_rev];omega,
      show b-k.rev.val=k.val+1 by rw [Fin.val_rev];omega,Nat.add_sub_cancel,Nat.add_sub_cancel]
  constructor
  · obtain ⟨m',g',eq',full'⟩ := v.at_full red full scale u' s lu
    have other := (t.address g' (t.repr _)).trans eq'
    refine ⟨m',full',f m',t.repr _,?_⟩
    have pn : p ∣ n := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have div : n/p=p^j.val*q^(k.val+1) := by
      unfold n index;rw [pow_succ' p,mul_assoc,Nat.mul_div_cancel_left _ t.hp.pos]
    have cmp : y.val ≡ (f m').val [MOD n/p] := by
      unfold location at me other
      dsimp only at me other
      rw [add_right_comm (t.key i) (u.val • (↑(n/p):ZMod n))] at me
      rw [add_right_comm (t.key i) (u'.val • (↑(n/p):ZMod n))] at other
      exact (orbit_low dvd_rfl pn u me).trans (orbit_low dvd_rfl pn u' other).symm
    rw [div] at cmp
    exact ⟨shared (cmp.of_dvd (Nat.dvd_mul_right _ _)),shared (cmp.of_dvd (Nat.dvd_mul_left _ _))⟩
  · obtain ⟨m',g',eq',full'⟩ := v.at_full red full scale u s' ls
    have other := (t.address g' (t.repr _)).trans eq'
    refine ⟨m',full',f m',t.repr _,?_⟩
    have qn : q ∣ n := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have div : n/q=p^(j.val+1)*q^k.val := by
      unfold n index;rw [pow_succ q,← mul_assoc,Nat.mul_div_cancel _ t.hq.pos]
    have cmp : y.val ≡ (f m').val [MOD n/q] := (orbit_low dvd_rfl qn s me).trans
      (orbit_low dvd_rfl qn s' other).symm
    rw [div] at cmp
    exact ⟨shared (cmp.of_dvd (Nat.dvd_mul_right _ _)),shared (cmp.of_dvd (Nat.dvd_mul_left _ _))⟩

end OrderFour.Advance
