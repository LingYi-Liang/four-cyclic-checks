import OrderFour.ReducedKernel

/- Cancellation of the L part in the local direction calculation.
Write B for the actual adjoint and L for the Fourier matrix masked
on the L entries. Only the two block commutations are needed. -/
set_option autoImplicit false
namespace OrderFour.Direct
variable {R : Type*} [Ring R]

theorem commute_transfer {F B L J E : R} {m : ℕ} (hf : F*B=m) (hb : B*F=m)
    (cancel : ∀ x y : R, x * (m:R) = y * (m:R) → x=y)
    (cols : J*(B*L)=B*L*J) (rows : E*(L*B)=L*B*E) :
    (F*J*B)*E*L = (L*J*B)*E*F := by
  apply cancel
  calc
    _ = F*J*B*(E*(L*B))*F := by rw [← hb];simp only [mul_assoc]
    _ = F*(J*(B*L))*B*E*F := by rw [rows];simp only [mul_assoc]
    _ = (m:R)*L*J*B*E*F := by rw [cols,← hf];simp only [mul_assoc]
    _ = (L*J*B)*E*F*m := by
      rw [mul_assoc (m:R),mul_assoc (m:R),mul_assoc (m:R),mul_assoc (m:R),
          Nat.cast_comm]

theorem remove_low {F B L J I C : R} (gram : B*F=0)
    (sep : I*(F*J*B)=(F*J*B)*I) (dual : L=L*C*B*I*F) :
    L*J*B=0 := by
  calc
    _ = L*C*B*(I*(F*J*B)) := by
      calc
        L*J*B = (L*C*B*I*F)*J*B := congrArg (fun x => x*J*B) dual
        _ = _ := by simp only [mul_assoc]
    _ = L*C*(B*F)*J*B*I := by rw [sep];simp only [mul_assoc]
    _ = 0 := by rw [gram,mul_zero,zero_mul,zero_mul,zero_mul]

theorem high_read {F B L H J I C E : R} (gram : B*F=0)
    (sep : I*(F*J*B)=(F*J*B)*I)
    (transfer : (F*J*B)*E*L=(L*J*B)*E*F)
    (dual : L=L*C*B*I*F) (front : H=(F*J*B)*E*H)
    (cover : F=L+H) : H=(F*J*B)*E*F := by
  have z : F*J*B*E*L=0 := by rw [transfer,remove_low gram sep dual,zero_mul,zero_mul]
  exact front.trans (by
    have h := congrArg (fun t : R => F*J*B*E*t) cover
    change F*J*B*E*F=F*J*B*E*(L+H) at h
    rw [mul_add,z,zero_add] at h
    exact h.symm)

end OrderFour.Direct
