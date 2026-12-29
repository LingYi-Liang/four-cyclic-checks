import OrderFour.BalanceClass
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




omit [NeZero p] [NeZero q] in
theorem near {n : ℕ} [NeZero n] {l : ZMod n} {u v : Fin p}
    (hp : p.Prime) (cp : Nat.Coprime p q) (sz : n=p^(j.val+1)*q^(k.val+1))
    (dv : p^a ∣ N)
    (e1 : (y.val:ZMod n)=l+u.val • (↑(n/p) : ZMod n))
    (e2 : (w.val:ZMod n)=l+v.val • (↑(n/p) : ZMod n)) (ne : u≠v) :
    Same p j.val y w ∧ Same q (k.val+1) y w ∧ ¬Same p (j.val+1) y w := by
  have pn : p ∣ n := by rw [sz];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have h := (orbit_low dvd_rfl pn u e1).trans (orbit_low dvd_rfl pn v e2).symm
  have s : n/p=p^j.val*q^(k.val+1) := by rw [sz,pow_succ' p,mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  rw [s] at h
  have qd := h.of_dvd (Nat.dvd_mul_left _ _)
  refine ⟨shared (h.of_dvd (Nat.dvd_mul_right _ _)),shared qd,?_⟩
  intro bad
  have pd := residue ((pow_dvd_pow p j.isLt).trans dv) bad
  apply ne
  apply orbit_ne hp pn l
  dsimp only
  rw [← e1,← e2,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd,sz,Nat.cast_mul]
  exact ((cp.pow _ _).cast (R:=ℤ)).mul_dvd pd.dvd qd.dvd

include t

omit [NeZero p] [NeZero q] in
theorem Interior.near_p (sub : R ⊆ D) {u v : Fin p} {s : Fin q}
    (ey : (y.val:ZMod (index p q j k))=location t i u s)
    (ew : (w.val:ZMod (index p q j k))=location t i v s) (ne : u≠v) :
    Aligned M q b (k.val+1) R π j y w := by
  let n := index p q j k
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  have changeOrder (u : Fin p) : location t i u s =
      t.key i + s.val • (↑(n/q) : ZMod n) + u.val • (↑(n/p) : ZMod n) := add_right_comm _ _ _
  obtain ⟨l,r,d⟩ := near (j:=j) (k:=k) t.hp t.cop rfl t.first
    (ey.trans (changeOrder u)) (ew.trans (changeOrder v)) ne
  refine ⟨t.hp,t.cop,t.eq,t.size,t.odd,?_,l,r,d⟩
  intro x hx z hz
  rw [← show k.rev.val=b-(k.val+1) from Fin.val_rev k]
  exact t.parent (sub hx) (sub hz)

omit [NeZero p] [NeZero q] in
theorem Interior.near_q (sub : R ⊆ D) {s v : Fin q} {u : Fin p}
    (ey : (y.val:ZMod (index p q j k))=location t i u s)
    (ew : (w.val:ZMod (index p q j k))=location t i u v) (ne : s≠v) :
    Aligned M p a (j.val+1) R ρ k y w := by
  have : NeZero (index p q j k) := ⟨mul_ne_zero
    (pow_ne_zero _ t.hp.ne_zero) (pow_ne_zero _ t.hq.ne_zero)⟩
  obtain ⟨l,r,d⟩ := near (j:=k) (k:=j) t.hq t.cop.symm (mul_comm _ _) t.second ey ew ne
  refine ⟨t.hq,t.cop.symm,t.eq,t.size.trans (mul_comm _ _),t.odd,?_,l,r,d⟩
  intro x hx z hz
  rw [← show j.rev.val=a-(j.val+1) from Fin.val_rev j]
  exact (t.parent (sub hx) (sub hz)).symm

end OrderFour.Advance
