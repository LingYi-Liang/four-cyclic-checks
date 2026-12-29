import OrderFour.Reach
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {a : Trace p} {b : Trace q}

def current (P : Plan X p) (Q : Plan X q) (a : Trace p) (b : Trace q) :=
  bucket P.seq Q.seq (digits a) (digits b)

structure At (P : Plan X p) (Q : Plan X q) (u v : ℕ) (a : Trace p) (b : Trace q) : Prop where
  le : weight a ≤ u
  re : weight b ≤ v
  valid : Valid P Q (current P Q a b) a.length b.length (u-weight a) (v-weight b)

omit [NeZero p] [NeZero q] in
theorem At.swap (r : At P Q u v a b) : At Q P v u b a := by
  refine ⟨r.re,r.le,?_⟩
  rw [current,bucket_swap]
  exact r.valid.swap

omit [NeZero p] [NeZero q] in
theorem current_fits {x} (h : x ∈ current P Q a b) :
    Fits (digits a) (P.seq x) ∧ Fits (digits b) (Q.seq x) := memBucket.mp h

omit [NeZero p] [NeZero q] in
theorem current_next (P : Plan X p) (Q : Plan X q) (a : Trace p) (b : Trace q)
    (i : Fin p) (t : Bool) :
    current P Q ((i,t)::a) b = child P (current P Q a b) a.length i := by
  ext x
  rw [current,digits_cons,child,current,mem_filter,memBucket,memBucket,fits_cons,digits_length]
  exact ⟨fun z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩,fun z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩⟩

def At.samples (r : At P Q u v a b) (hp : 2 ≤ p) (cop : Nat.Coprime p q) :
    Samples p a u (fun w => mass P.seq Q.seq w (digits b)) := by
  let z := r.valid.samples (u:=u) (a:=a) hp cop (fun _ hx => (current_fits hx).1)
  refine ⟨z.size,z.tree,z.copies,z.cop,z.total,?_⟩
  intro w le
  have eq : node P (current P Q a b) w = bucket P.seq Q.seq w (digits b) := by
    ext x
    rw [node,current,mem_filter,memBucket,memBucket]
    exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨t.1.shorten le,t.2⟩,t.1⟩⟩
  exact (z.reproduce w le).trans (congrArg (z.copies*·) (congrArg Finset.card eq))

theorem At.produce (r : At P Q u v a b) (hp : 2 ≤ p) (hq : 2 ≤ q) (cop : Nat.Coprime p q) :
    Local P.seq Q.seq u v 1 a b := by
  refine ⟨r.le,r.re,?_,⟨r.samples hp cop⟩,?_⟩
  · rw [one_mul]; exact r.valid.size
  · have e : (fun w => mass P.seq Q.seq (digits a) w) =
        (fun w => mass Q.seq P.seq w (digits a)) :=
      funext fun _ => congrArg Finset.card (bucket_swap _ _ _ _)
    rw [e]
    exact ⟨r.swap.samples hq cop.symm⟩

theorem At.nonempty (r : At P Q u v a b) : (current P Q a b).Nonempty := by
  apply card_pos.mp
  rw [r.valid.size]
  exact Nat.mul_pos (Nat.pow_pos (NeZero.pos _)) (Nat.pow_pos (NeZero.pos _))

theorem At.split (r : At P Q u v a b)
    (sel : ∀ x ∈ current P Q a b, a.length ∈ P.marks x) (i : Fin p) :
    At P Q u v ((i,true)::a) b := by
  obtain ⟨x,hx⟩ := r.nonempty
  have bound : 0 < u-weight a := by
    rw [← r.valid.left x hx]
    exact card_pos.mpr ⟨a.length,mem_filter.mpr ⟨sel x hx,le_rfl⟩⟩
  refine ⟨by simp only [weight,if_true];omega,r.re,?_⟩
  rw [current_next,List.length_cons,weight,if_pos rfl,← Nat.sub_sub]
  exact r.valid.branch sel i

omit [NeZero p] [NeZero q] in
theorem At.skip (r : At P Q u v a b) {i : Fin p}
    (skip : ∀ x ∈ current P Q a b, a.length ∉ P.marks x ∧ P.seq x a.length=i) :
    At P Q u v ((i,false)::a) b := by
  refine ⟨by simpa [weight] using r.le,r.re,?_⟩
  rw [current_next,List.length_cons,fixedChild (fun x hx => (skip x hx).2),if_pos rfl]
  simpa only [weight,Bool.false_eq_true,if_false,Nat.add_zero] using r.valid.skip skip

theorem At.read (r : At P Q u v a b)
    (past : Reach P.seq Q.seq u v 1 a b) (hp : 2 ≤ p) (hq : 2 ≤ q) (cop : Nat.Coprime p q)
    (go : Ready P (current P Q a b) a.length)
    {x} (hx : x ∈ current P Q a b) :
    let next := (P.seq x a.length,decide (a.length ∈ P.marks x))::a
    At P Q u v next b ∧ Reach P.seq Q.seq u v 1 next b ∧ x ∈ current P Q next b := by
  dsimp only
  have mem (t : Bool) : x ∈ current P Q ((P.seq x a.length,t)::a) b := by
    rw [current_next]
    exact mem_filter.mpr ⟨hx,rfl⟩
  rcases go with sel|⟨i,sk⟩
  · rw [decide_eq_true (sel _ hx)]
    exact ⟨r.split sel _,Reach.lb past (fun j => (r.split sel j).produce hp hq cop) _,mem _⟩
  · rw [decide_eq_false (sk _ hx).1,(sk _ hx).2]
    exact ⟨r.skip sk,Reach.ls past (fun y hy => (sk y hy).2) ((r.skip sk).produce hp hq cop),
      (sk _ hx).2 ▸ mem false⟩

end OrderFour.Selections
