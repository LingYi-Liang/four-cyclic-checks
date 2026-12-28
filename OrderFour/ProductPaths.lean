import OrderFour.StreamCounts

/- A family of concrete instances of the crossing lemma. One may
branch, skip, interleave the two axes and continue with fixed tails. -/
set_option autoImplicit false
namespace OrderFour.Histories
open Finset

variable {p q u v k : ℕ}

def BranchAt (T : Conditional p) (a : Trace p) : Prop :=
  ∀ i, T.count (digits a) = p * T.count (i::digits a)

inductive Path (T : Conditional p) (u : ℕ) : Trace p → Prop
  | start (root : T.count [] = p^u) : Path T u []
  | split {a} (prev : Path T u a) (room : weight a < u) (full : BranchAt T a)
      (i : Fin p) : Path T u ((i,true)::a)
  | skip {a} (prev : Path T u a) {i : Fin p} (only : Concentrated T.count (digits a) i) :
      Path T u ((i,false)::a)

theorem Path.number {T : Conditional p} {a : Trace p} (hp : 0 < p) (h : Path T u a) :
    weight a ≤ u ∧ T.count (digits a) = p^(u-weight a) := by
  induction h with
  | start root => simpa [digits,weight] using root
  | @split a _ room full i ih =>
    have e := (full i).symm.trans ih.2
    rw [show u-weight a = u-(weight a+1)+1 by omega,pow_succ'] at e
    rw [weight,if_pos rfl,digits_cons]
    exact ⟨room,Nat.mul_left_cancel hp e⟩
  | skip _ only ih =>
    simp only [weight,Bool.false_eq_true,if_false,add_zero,digits_cons]
    exact ⟨ih.1,only.1.trans ih.2⟩

theorem Path.lookback {T : Conditional p} {a : Trace p} (h : Path T u a)
    {w : Trace p} {i : Fin p} {s : Bool} (le : ((i,s)::w) <:+ a) :
    Path T u w ∧ (s=true → ∀ j, Path T u ((j,true)::w)) ∧
    (s=false → Concentrated T.count (digits w) i) := by
  induction h with
  | start _ => simp at le
  | split h room full j ih =>
    rcases List.suffix_cons_iff.mp le with e|sub
    · obtain ⟨ee,rfl⟩ := List.cons.inj e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ee
      exact ⟨h,fun _ l => .split h room full l,by simp⟩
    · exact ih sub
  | skip h only ih =>
    rcases List.suffix_cons_iff.mp le with e|sub
    · obtain ⟨ee,rfl⟩ := List.cons.inj e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ee
      exact ⟨h,by simp,fun _ => only⟩
    · exact ih sub

theorem Conditional.sum_children (T : Conditional p) (hp : 0 < p) (w : Word p) :
    ∑ i : Fin p, T.count (i::w) = T.count w := by
  rcases T.step w with full|⟨j,hj⟩
  · apply Nat.mul_left_cancel hp
    rw [mul_sum]
    simp only [← full,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  · simp_rw [hj]
    simp

theorem productAxis (T : Conditional p) (U : Conditional q) (u v k : ℕ) (hp : 0 < p) :
    Axis p q u (fun i j => k * T.count i * U.count j)
      (fun a b => Path T u a ∧ Path U v b) := by
  constructor
  · intro a b h
    exact (h.1.number hp).1
  · intro a b
    rw [← sum_mul,← mul_sum,T.sum_children hp]
  · intro a b h
    refine ⟨⟨k * U.count (digits b),fun _ => T,1,Nat.coprime_one_right _,
      fun _ => (h.1.number hp).2,?_⟩⟩
    intro z _
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,one_mul]
    ring
  · intro a b w i s h sub
    obtain ⟨hw,full,only⟩ := h.1.lookback sub
    refine ⟨b,List.suffix_rfl,⟨hw,h.2⟩,fun e j => ⟨full e j,h.2⟩,?_⟩
    intro hs z _
    have f := only hs
    exact ⟨by simp only [f.1],fun j ne => by simp only [f.2 j ne,mul_zero,zero_mul]⟩

theorem productReadings (T : Conditional p) (U : Conditional q) (u v : ℕ)
    (hp : 2 ≤ p) (hq : 4 < q) (cp : Nat.Coprime p q) (hk : 0 < k) (sk : k ≤ 2) :
    Readings p q u v k (fun i j => k * T.count i * U.count j)
      (fun a b => Path T u a ∧ Path U v b) := by
  refine ⟨hp,hq,hk,sk,cp,productAxis _ _ _ _ _ (by omega),?_,?_⟩
  · have eq : (fun j i => k * T.count i * U.count j) =
        (fun j i => k * U.count j * T.count i) := by funext i j;ring
    rw [eq,show (fun (b : Trace q) (a : Trace p) => Path T u a ∧ Path U v b) =
      (fun b a => Path U v b ∧ Path T u a) from funext fun _ => funext fun _ => propext and_comm]
    exact productAxis _ _ _ _ _ (by omega)
  · intro a b f
    rw [(f.1.number (by omega)).2,(f.2.number (by omega)).2]

end OrderFour.Histories
