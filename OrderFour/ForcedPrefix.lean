import OrderFour.LeastStage
import OrderFour.TwoOrders
import OrderFour.Preliminary
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {S U V Z : Finset (Place N)}
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {i : Fin p}
variable {ρ : ZMod N →+* ZMod (q^b)} {k : Fin b}
variable {f g : ZMod N → Bool}
variable (env : Setting p q a b M A B)

/- A varying digit pins the complementary prefix by the additive
order of the primary part of a row difference. -/
omit [NeZero q] in
theorem pin (π : ZMod N →+* ZMod (p^a)) (hp : p.Prime) (dv : p^a ∣ N) (lt : r<a)
    (h : Same p r x z) (diff : digitsOf π x r≠digitsOf π z r)
    (ann : (p:ZMod N)^a ∣ (x-z)*(y-w)) : Same p (a-r) y w := by
  obtain ⟨m,eq⟩ := dv
  let j : Fin a := (⟨r,lt⟩ : Fin a).rev
  have ord := digit_order (x:=x) (z:=z) (j:=j) (π:=π) hp eq (by rw [show j.rev.val=r by simp [j]];exact h)
    (by rw [show j.rev.val=r by simp [j]];exact diff)
  rw [cofactor_order eq π,show j.val+1=a-r by simp only [j,Fin.val_rev];omega] at ord
  have zero : π ((x-z)*(y-w))=0 := by
    obtain ⟨t,h⟩ := ann
    rw [h,map_mul,map_pow,map_natCast,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
  have mult : (y-w).val • π (x-z)=0 := by
    rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm,zero]
  have d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr mult
  rw [ord] at d
  have k : (↑(p^(a-r)):ZMod N) ∣ ((y-w).val:ZMod N) := Nat.cast_dvd_cast d
  rw [ZMod.natCast_zmod_val,Nat.cast_pow] at k
  exact k

def Dynamic (π : ZMod N →+* ZMod (p^a)) (r : ℕ) (D : Finset (ZMod N)) :=
  r<a → ∃ x ∈ D, ∃ z ∈ D, digitsOf π x r≠digitsOf π z r

omit [NeZero q] in
theorem Dynamic.pin (vary : Dynamic π r R) (hp : p.Prime) (dv : p^a ∣ N)
    (same : ∀ x ∈ R, ∀ z ∈ R, Same p r x z)
    (ann : ∀ x ∈ R, ∀ z ∈ R, (p:ZMod N)^a ∣ (x-z)*(y-w)) : Same p (a-r) y w := by
  by_cases lt : r<a
  · obtain ⟨x,hx,z,hz,diff⟩ := vary lt
    exact OrderFour.Process.pin π hp dv lt (same _ hx _ hz) diff (ann _ hx _ hz)
  rw [Same,Nat.sub_eq_zero_of_le (le_of_not_gt lt),pow_zero]
  exact one_dvd _

omit [NeZero N] [NeZero q] in
theorem Dynamic.mono (vary : Dynamic π r R) (inc : R ⊆ D) : Dynamic π r D := by
  intro h
  obtain ⟨x,hx,z,hz,d⟩ := vary h
  exact ⟨x,inc hx,z,inc hz,d⟩

include env
theorem Lowest.active (lo : Lowest M A B e π ρ S) {l : Place N} (h : l ∈ S) :
    Dynamic π l.row.l l.row.pts ∧ Dynamic ρ l.row.r l.row.pts :=
  ⟨lo.changes env h,lo.swap.changes env.swap
    (x:=l.swap) (mem_map.mpr ⟨l,h,rfl⟩)⟩

theorem Setting.gate (root : Root p q r s A D)
    (lp : Dynamic π r D) (lq : Dynamic ρ s D) (a0 : r≤a) (b0 : s≤b)
    (step : Switch M A B e D W f g) : Gate p q a b M A B D W e f g r s (a-r) (b-s) := by
  refine ⟨root,⟨(step.rows false).cols,?_⟩,Nat.add_sub_of_le a0,Nat.add_sub_of_le b0,step⟩
  intro y hy w hw
  have d : (↑M:ZMod N)=(p:ZMod N)^a*(q:ZMod N)^b := by
    rw [env.sz,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  constructor
  · intro h
    refine ⟨lp.pin env.hp env.divleft (fun _ hx _ hz => (root.common hx hz).1) ?_,
      lq.pin env.hq env.swap.divleft (fun _ hx _ hz => (root.common hx hz).2) ?_⟩
    · intro x hx z hz
      have := step.sub x hx z hz y hy w h
      rw [d] at this
      exact (dvd_mul_right _ _).trans this
    intro x hx z hz
    have := step.sub x hx z hz y hy w h
    rw [d] at this
    exact (dvd_mul_left _ _).trans this
  rintro ⟨u,v⟩
  apply complete_label env.sp env.eq env.odd env.two step hw hy
  intro x hx z hz
  rw [env.sz,Nat.cast_mul]
  apply ((env.cop.pow a b).cast (R:=ZMod N)).mul_dvd
  · rw [Nat.cast_pow]
    exact (root.common hx hz).1.product u.symm (by omega)
  rw [Nat.cast_pow]
  exact (root.common hx hz).2.product v.symm (by omega)

end OrderFour.Process
