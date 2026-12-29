import OrderFour.Pairing
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {a : Trace p} {b : Trace q}

structure Two (P : Plan X p) (Q : Plan X q) (u v : ℕ) (a : Trace p) (b : Trace q)
    (g : X → Bool) : Prop where
  le : weight a ≤ u
  re : weight b ≤ v
  valid : ∀ j : Bool, Valid P Q (side (current P Q a b) g j) a.length b.length
      (u-weight a) (v-weight b)

variable {g : X → Bool}

omit [NeZero p] [NeZero q] in
theorem Two.swap (r : Two P Q u v a b g) : Two Q P v u b a g := by
  refine ⟨r.re,r.le,fun j => ?_⟩
  rw [current,bucket_swap]
  exact (r.valid j).swap

omit [NeZero p] [NeZero q] in
theorem Two.count (r : Two P Q u v a b g) :
    (current P Q a b).card=2*p^(u-weight a)*q^(v-weight b) := by
  rw [← split_card _ g,(r.valid false).size,(r.valid true).size,← two_mul,mul_assoc]

def Two.sample (r : Two P Q u v a b g) (hp : 2≤p) (cp : Nat.Coprime p q) :
    Samples p a u (fun w => mass P.seq Q.seq w (digits b)) := by
  let pop := current P Q a b
  let c := fun j => (r.valid j).samples (a:=a) (u:=u) hp cp
    (fun x hx => (current_fits (mem_filter.mp hx).1).1)
  refine (c false).combine (c true) ?_
  intro w le
  have split (j) : node P (side pop g j) w =
      side (bucket P.seq Q.seq w (digits b)) g j := by
    ext x
    rw [node,side,side,mem_filter,mem_filter,mem_filter,memBucket]
    unfold pop current
    rw [memBucket]
    exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,fun h =>
      ⟨⟨⟨h.1.1.shorten le,h.1.2⟩,h.2⟩,h.1.1⟩⟩
  change _ = (node P (side pop g false) w).card + (node P (side pop g true) w).card
  rw [split,split,split_card]
  rfl

theorem Two.local_data (r : Two P Q u v a b g) (hp : 2≤p) (hq : 2≤q) (cp : Nat.Coprime p q) :
    Local P.seq Q.seq u v 2 a b := by
  refine ⟨r.le,r.re,r.count,⟨r.sample hp cp⟩,?_⟩
  have sw : (fun w => mass P.seq Q.seq (digits a) w) =
      (fun w => mass Q.seq P.seq w (digits a)) :=
    funext fun _ => congrArg Finset.card (bucket_swap _ _ _ _)
  rw [sw]
  exact ⟨r.swap.sample hq cp.symm⟩

omit [NeZero p] [NeZero q] in
theorem Two.zero_odd (r : Two P Q u v a b g) (hp : Odd p) (hq : Odd q) :
    (OrderFour.Uniform.zeros g (current P Q a b)).card%2=1 := by
  change (side _ g false).card%2=1
  rw [(r.valid false).size,← Nat.odd_iff]
  exact (hp.pow).mul hq.pow

omit [NeZero p] [NeZero q] in
theorem side_child (P : Plan X p) (Q : Plan X q) (g : X → Bool) (j : Bool) (i : Fin p)
    (t : Bool) (a : Trace p) (b : Trace q) :
    side (current P Q ((i,t)::a) b) g j =
      child P (side (current P Q a b) g j) a.length i := by
  ext x
  rw [current_next,child,side,side,child,mem_filter,mem_filter,mem_filter,mem_filter]
  exact ⟨fun e => ⟨⟨e.1.1,e.2⟩,e.1.2⟩,fun e => ⟨⟨e.1.1,e.2⟩,e.1.2⟩⟩

theorem Two.split (r : Two P Q u v a b g)
    (act : ∀ x ∈ current P Q a b, a.length ∈ P.marks x) (i : Fin p) :
    Two P Q u v ((i,true)::a) b g := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (side (current P Q a b) g false).card by
    rw [(r.valid false).size]
    exact Nat.mul_pos (Nat.pow_pos (NeZero.pos _)) (Nat.pow_pos (NeZero.pos _)))
  have room : 0<u-weight a := by
    rw [← (r.valid false).left _ hx]
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨act _ (mem_filter.mp hx).1,le_rfl⟩⟩
  refine ⟨by simp only [weight,if_true];omega,r.re,fun j => ?_⟩
  rw [side_child,List.length_cons,weight,if_pos rfl,← Nat.sub_sub]
  exact (r.valid j).branch (fun _ hy => act _ (mem_filter.mp hy).1) _

theorem Two.skip (r : Two P Q u v a b g) (hp : 2≤p) {i}
    (fix : Fixed P.seq Q.seq a b i) : Two P Q u v ((i,false)::a) b g := by
  have val (j) := r.valid j
  refine ⟨by simpa [weight] using r.le,r.re,fun j => ?_⟩
  have sel : ∀ x ∈ side (current P Q a b) g j, a.length ∉ P.marks x ∧
      P.seq x a.length=i := by
    intro x hx
    let t := fun w : Word q => Q.seq x w.length
    have h := (val j).exact.fixRight t
    exact ⟨h.fixed hp (j:=i) (fun _ hy => fix _ (mem_filter.mp (mem_filter.mp hy).1).1)
      x (mem_filter.mpr ⟨hx,Q.selfPass _ _⟩),fix _ (mem_filter.mp hx).1⟩
  rw [side_child,fixedChild (fun y hy => (sel y hy).2),if_pos rfl]
  simpa only [List.length_cons,weight,Bool.false_eq_true,if_false,Nat.add_zero] using (r.valid j).skip sel

end OrderFour.Selections
