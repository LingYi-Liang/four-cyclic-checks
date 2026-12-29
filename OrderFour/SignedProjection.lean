import OrderFour.CompleteAxis
set_option autoImplicit false
noncomputable section
namespace OrderFour.Small
open Finset OrderFour.Pure Contrast Tables Tiling
open scoped Classical
variable {N p q a b : ℕ} {B : Finset (ZMod N)}

variable [NeZero N] {d : ZMod N} {c : ℕ}

theorem tally_local (B : Finset (ZMod N)) (d : ZMod N) (k : ℕ) :
    coeff (tally B d) k = mask B (k • d) := by
  have he := Finset.sum_fiberwise_of_maps_to' (s:=B) (t:=univ)
    (g:=fun y => y*d) (fun _ _ => mem_univ _) (fun u => ZMod.stdAddChar (u*(k:ZMod N)))
  simpa [coeff,tally,mask,nsmul_eq_mul,mul_left_comm,mul_comm,mul_assoc] using he

theorem unless_binary {k : ℕ} (odd : Odd k) (two : 2 ∣ N)
    (no : mask B (k • d) ≠ 0) :
    ∃ x, diff (↑(N/2)) (tally B d) x ≠ 0 := by
  by_contra! eq
  let s := (↑(N/2) : ZMod N)
  have h : differences [s] (tally B d) = 0 := funext eq
  have bad := (zero_differences [s] (tally B d) k).mp
    (by simp only [h,coeff,Pi.zero_apply,Int.cast_zero,zero_mul,sum_const_zero])
  rw [tally_local] at bad
  obtain ⟨u,hu,killed⟩ := bad.resolve_left no
  rw [List.mem_singleton.mp hu,mul_comm,← nsmul_eq_mul] at killed
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  rw [step_order Nat.prime_two two] at dvd
  rw [Nat.odd_iff] at odd
  omega

omit [NeZero N] in
theorem witness {w : ZMod N} (h : tally B d w ≠ 0) : ∃ y ∈ B, y*d=w := by
  have ne : (B.filter fun y => y*d=w).Nonempty := by
    apply Finset.card_pos.mp
    unfold tally at h
    omega
  obtain ⟨y,hy⟩ := ne
  exact ⟨y,mem_filter.mp hy⟩

omit [NeZero N] in
theorem see {t s u x : ZMod N} (ks : c • s = 0) (ku : c • u=0)
    (nz : diff s (tally B d) (x+t+u) ≠ 0) :
    ∃ y ∈ B, c • (y*d) = c • (x+t) := by
  by_cases h : tally B d (x+t+u)=0
  · obtain ⟨y,mem,eq⟩ := witness (show tally B d (x+t+u+s) ≠ 0 from by
      intro he;exact nz (by rw [diff,h,he,sub_zero]))
    exact ⟨y,mem,by rw [eq,smul_add,ks,add_zero,smul_add,ku,add_zero]⟩
  obtain ⟨y,mem,eq⟩ := witness h
  exact ⟨y,mem,by rw [eq,smul_add,ku,add_zero]⟩

theorem vanishing_step (hp : p.Prime) (dv : p ∣ N) (cc : p ∣ c) :
    c • (↑(N/p):ZMod N) = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [step_order hp dv];exact cc)

/-- A missing branch of the projection of B makes one entire
slice of the signed table vanish. This holds at every translate. -/
theorem omit_axis {s u : ZMod N} (hp : p.Prime) (eq : N=p^a*c)
    (ha : 0<a) (cop : Nat.Coprime p c)
    (ks : c • s=0) (ku : c • u=0) (no : ¬Complete p a B (c • d)) (x : ZMod N) :
    ∃ i : Fin p, ∀ j : ℕ, diff s (tally B d) (x+i.val • (↑(N/p):ZMod N)+j • u)=0 := by
  have dv : p ∣ N := by rw [eq];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  by_contra! bad
  apply no
  apply projected hp eq cop (step_order hp dv) x
  intro i
  obtain ⟨j,hj⟩ := bad i
  exact see ks (by rw [smul_comm,ku,smul_zero]) hj

end OrderFour.Small
