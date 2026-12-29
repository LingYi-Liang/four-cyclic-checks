import OrderFour.ParityWeights
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable {ι : Type} [Fintype ι] {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N}
variable {i k : ι} {d n : ℕ} [NeZero n]


omit [NeZero n] in
theorem pattern [NeZero p] [NeZero q]
    (sp : Spectral A B) (eq : N=4*M) (odd : Odd M) (two : B.card%4=2)
    (s : Partition A B (twisted (shearPhase e)) P Q)
    (rep : ∀ i, f i ∈ Q i)
    (sub : D ⊆ A) (even : 2 ∣ D.card) (hx : x ∈ D) (hz : z ∈ D) (ne : x≠z)
    (hp : p.Prime) (hq : q.Prime) (ha : 0<a) (hb : 0<b)
    (ord : addOrderOf (4 • (x-z))=n) (size : n=p^a*q^b)
    (shape : ∀ i, x ∈ P i → z ∈ P i → (P i).card%2=1 ∨ P i=D)
    (unique : ∀ i, P i=D → ∀ k, P k=D → ((f i).val:ZMod n)=(f k).val → i=k)
    (L : ZMod n) :
    ∃ r : Fin p → Bool, ∃ t : Fin q → Bool,
      ∀ (i : Fin p) (k : Fin q), fullAt D P f (L+i.val • (↑(n/p) : ZMod n)+k.val • (↑(n/q) : ZMod n)) ↔ r i=t k := by
  have : NeZero n := ⟨size.symm ▸ mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  let u := (↑(n/p) : ZMod n)
  let v := (↑(n/q) : ZMod n)
  let lab (i : Fin p) (k : Fin q) := L+i.val • u+k.val • v
  let w (i : Fin p) (k : Fin q) := whole D P f (lab i k)
  have rule : Square (groupWeight (Rect.weight M e P Q f x z) (fun i => (f i).val)) u v :=
    local_rectangle sp eq odd s f rep (sub hx) (sub hz) ne hp hq ha hb ord size
  have law := rule.all (p:=p) (q:=q) L
  have binary (i k) : w i k=0 ∨ w i k=1 := by unfold w whole; split <;> simp
  have mix (i r : Fin p) (k l : Fin q) : (w i k+w r l)%2=(w i l+w r k)%2 := by
    have t := congrArg (fun a : ℤ => (a:ZMod 2)) (law i r k l)
    simp only [orbit,Int.cast_add,compression two even s hx hz shape unique] at t
    have h : ((w i k+w r l:ℤ):ZMod 2)=((w i l+w r k:ℤ):ZMod 2) := by
      rw [Int.cast_add,Int.cast_add];exact t
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp h
  obtain ⟨r,t,h⟩ := parity binary mix
  refine ⟨r,t,fun i k => ?_⟩
  rw [← h]
  simp only [w,whole,lab,u,v,ite_eq_left_iff,zero_ne_one,imp_false,not_not]

end OrderFour.Advance
