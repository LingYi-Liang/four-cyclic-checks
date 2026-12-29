import OrderFour.Schedule
import OrderFour.AxisOnly
set_option autoImplicit false
noncomputable section
namespace OrderFour.Terminal
open History Changes Rect Finset Selections Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Tiling.Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

open Histories Atoms Tiling
variable {D W : Finset (Cyclic p q a b)}
variable {c t : Cyclic p q a b → Bool}
variable {H H' : Cyclic p q a b → Cyclic p q a b → Finset (Fin a)}
variable {G G' : Cyclic p q a b → Cyclic p q a b → Finset (Fin b)}
variable {τ : Perms p} {σ : Perms q}

variable {R S T : Finset (Cyclic p q a b)}
variable {x y z : Cyclic p q a b}

/-- A complete odd label. The congruence leaves both binary digits free. -/
def Together (R : Finset (Cyclic p q a b)) :=
  ∀ x ∈ R, ∀ y ∈ R, (↑(p^a*q^b) : Cyclic p q a b) ∣ x-y

omit [NeZero p] [NeZero q] in
theorem together (h : Primes p q) (rp : ∀ x ∈ R, ∀ y ∈ R, Same p a x y)
    (rq : ∀ x ∈ R, ∀ y ∈ R, Same q b x y) : Together R := by
  intro x hx y hy
  rw [Nat.cast_mul]
  apply ((h.pq.pow a b).cast (R:=Cyclic p q a b)).mul_dvd
  · rw [Nat.cast_pow]; exact rp _ hx _ hy
  · rw [Nat.cast_pow]; exact rq _ hx _ hy

omit [NeZero p] [NeZero q] in
theorem binary_order (t : Together R) (hx : x ∈ R) (hz : z ∈ R) :
    (4:ℕ) • (x-z) = 0 := by
  obtain ⟨w,hw⟩ := t x hx z hz
  rw [hw,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul,← Nat.mul_assoc,ZMod.natCast_self,zero_mul]

theorem Together.cap (h : Primes p q) (sp : Spectral A B) (two : B.card%4=2)
    (t : Together R) (sub : R ⊆ A) : R.card ≤ 2 := by
  let S := OrderFour.Pure.flip (OrderFour.Pure.positions 2 2 B)
  let m := Rect.colour (Nat.mul_assoc 4 (p^a) (q^b))
  let key := fun x : ↥R => (Digits.split 2 S (m x.val)).1
  have co : Nat.Coprime 4 (p^a*q^b) :=
    (h.cp.pow 2 a).mul_right (h.cq.pow 2 b)
  have inj : Function.Injective key := by
    intro x z eq
    by_contra ne
    have van := sp.symm.2.2 _ (sub x.property) _ (sub z.property)
      (fun e => ne (Subtype.ext e))
    have pure := strip_constant (Nat.mul_assoc 4 _ _) co sp.symm.1 van (by
      intro y _ w _
      rw [nsmul_eq_mul,mul_left_comm,← nsmul_eq_mul 4,
        binary_order t x.property z.property,mul_zero])
    have hit := cofactor_hit (d:=2) Nat.prime_two (Nat.mul_assoc _ _ _) m sp.symm.1 pure
    exact Digits.hit_ne S hit eq
  have cap := Fintype.card_le_of_injective key inj
  simp only [Fintype.card_coe,Digits.Letters,Fintype.card_fun,Fintype.card_fin,
    S,OrderFour.Pure.card_flip] at cap
  have low : (OrderFour.Pure.positions 2 2 B).card ≤ 1 := by
    by_contra! bad
    have div : 4 ∣ B.card :=
      (pow_dvd_pow 2 (show 2 ≤ (OrderFour.Pure.positions 2 2 B).card from bad)).trans
        (OrderFour.Pure.divides Nat.prime_two _ _)
    omega
  exact cap.trans (Nat.pow_le_pow_right (by decide : 0<2) low)

omit [NeZero p] [NeZero q] in
theorem Together.join (t : Together R) (u : Together S) (hx : x ∈ R) (sx : x ∈ S) :
    Together (R ∪ S) := by
  have aux (v) (hv : v ∈ R ∪ S) : (↑(p^a*q^b):Cyclic p q a b) ∣ v-x :=
    (mem_union.mp hv).elim (fun a => t _ a _ hx) (fun a => u _ a _ sx)
  intro y hy z hz
  rw [← sub_sub_sub_cancel_right y z x]
  exact dvd_sub (aux _ hy) (aux _ hz)

theorem Together.fixed (h : Primes p q) (t : Together R) (hx : x ∈ R) (hz : z ∈ R) :
    lettersP h x = lettersP h z ∧ lettersQ h x = lettersQ h z := by
  let c := h.coords a b
  let r := (RingHom.fst (ZMod (2^2) × ZMod (p^a)) (ZMod (q^b))).comp c.toRingHom
  have p0 : (4*q^b) • (x-z)=0 := by rw [mul_smul,smul_comm (4:ℕ),binary_order t hx hz,smul_zero]
  have q0 : (4*p^a) • (x-z)=0 := by rw [mul_smul,smul_comm (4:ℕ),binary_order t hx hz,smul_zero]
  have ep := (cofactor_kernel (m:=p^a) (by ring) ((RingHom.snd _ _).comp r) _).mp p0
  have eq := (cofactor_kernel (m:=q^b) (mul_comm _ _) ((RingHom.snd _ _).comp c.toRingHom) _).mp q0
  rw [map_sub,sub_eq_zero] at ep eq
  exact ⟨congrArg seq ep,congrArg seq eq⟩

end OrderFour.Terminal
