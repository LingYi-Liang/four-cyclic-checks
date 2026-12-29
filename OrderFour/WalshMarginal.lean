import OrderFour.HiddenCorner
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
variable [Fintype ι] {u : Fin p} {s : Fin q}
open Changes
variable (g : ManyColours t i)


omit [Fintype ι] [NeZero p] [NeZero q] in
theorem four_indicator (eq : N=4*M) (odd : Odd M)
    (e : Bool) {a b c : ZMod N}
    (ab : colour eq a≠colour eq b) (ac : colour eq a≠colour eq c)
    (bc : colour eq b≠colour eq c) (u v : ZMod N) :
    (if colour eq u=colour eq v then (4:ℤ) else 0) =
      1 + score e M a b v*score e M a b u + score e M a c v*score e M a c u +
        score e M b c v*score e M b c u := by
  have alg (u : ZMod N) :
      score e M b c u=score e M a b u*score e M a c u := by
    unfold score
    rw [mul_mul_mul_comm,sign_square,one_mul]
  have step (x y : ℤ) (h : x=1 ∨ x= -1) (k : y=1 ∨ y= -1) :
      (x=y ↔ x*y=1) ∧ (x*y=1 ∨ x*y= -1) := by
    rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> decide
  obtain ⟨first,f⟩ := step _ _ (score_values M e v a b) (score_values M e u a b)
  obtain ⟨second,s⟩ := step _ _ (score_values M e v a c) (score_values M e u a c)
  have k : colour eq u=colour eq v ↔
      score e M a b v*score e M a b u=1 ∧ score e M a c v*score e M a c u=1 := by
    rw [← first,← second]
    exact ⟨fun d => ⟨flat_score eq e a b d.symm,flat_score eq e a c d.symm⟩,
      fun ⟨h,l⟩ => (three_tones eq odd ab ac bc
        ((compare_sign _ _).mpr h) ((compare_sign _ _).mpr l)).symm⟩
  rw [alg v,alg u,mul_mul_mul_comm (score e M a b v) (score e M a c v)]
  simp only [k]
  rcases f with f|f <;> rcases s with s|s <;> rw [f,s] <;> decide

def digit_count (eq : N=4*M) (D : Finset (ZMod N)) (d : ZMod N → Fin p)
    (a : Fin p) (c : ZMod 4) : ℤ :=
  (((D.filter (fun x => d x=a)).filter (fun x => colour eq x=c)).card:ℤ)

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem three_counts (eq : N=4*M) (odd : Odd M)
    (d : ZMod N → Fin p) {a b c : ZMod N}
    (ab : colour eq a≠colour eq b) (ac : colour eq a≠colour eq c)
    (bc : colour eq b≠colour eq c)
    (h1 : EqualCounts D d (score e M a b)) (h2 : EqualCounts D d (score e M a c))
    (h3 : EqualCounts D d (score e M b c))
    (u v : Fin p) (k : ZMod 4) :
    4*(digit_count eq D d u k-digit_count eq D d v k) =
      ((D.filter (fun x => d x=u)).card:ℤ)-((D.filter (fun x => d x=v)).card:ℤ) := by
  let z : ZMod N := k.val
  have hz : colour eq z=k := by rw [show z=(k.val:ZMod N) from rfl,map_natCast,ZMod.natCast_zmod_val]
  have total (i) :
      4*digit_count eq D d i k=((D.filter (fun x => d x=i)).card:ℤ) +
      score e M a b z * (∑ x ∈ D with d x=i, score e M a b x) +
      score e M a c z * (∑ x ∈ D with d x=i, score e M a c x) +
      score e M b c z * (∑ x ∈ D with d x=i, score e M b c x) := by
    let S := D.filter (fun x => d x=i)
    have val := sum_congr (s₁:=S) (s₂:=S) rfl (fun x _ => four_indicator eq odd e ab ac bc x z)
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,hz,sum_add_distrib,sum_add_distrib,
      sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at val
    exact val
  rw [mul_sub,total,total,h1 u v,h2 u v,h3 u v]
  ring

end OrderFour.Advance
