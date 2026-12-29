import OrderFour.FinalPair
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

variable {ι : Type} {P Q : ι → Finset (Cyclic p q a b)} {i j : ι}

theorem split_inputs {Z : Type} (f : ι → Z) [DecidableEq ι] {I J : Finset ι}
    (dis : Disjoint I J) :
    (I ∪ J).val.map f=I.val.map f + J.val.map f := by
  rw [← disjUnion_eq_union I J dis]
  exact Multiset.map_add _ _ _

theorem as_batch {Z : Type} (I : Finset ι) (f : ι → Z) :
    (univ : Finset ↥I).val.map (fun i => f i.val)=I.val.map f := by
  let m := Function.Embedding.subtype (fun x => x ∈ I)
  have h : I.attach.val.map m=I.val := by
    rw [← Finset.map_val]
    exact congrArg Finset.val attach_map_val
  rw [univ_eq_attach]
  exact (Multiset.map_map f (⇑m) I.attach.val).symm.trans (congrArg (Multiset.map f) h)

theorem sum_program {m n m' n' : Multiset (Box (4*p^a*q^b) a b)}
    (one : Program (p^a*q^b) A B e (lettersP h) (lettersQ h) m n)
    (two : Program (p^a*q^b) A B e (lettersP h) (lettersQ h) m' n') :
    Program (p^a*q^b) A B e (lettersP h) (lettersQ h) (m+m') (n+n') := by
  apply (one.disjoint m').trans
  rw [add_comm n m',add_comm n n']
  exact two.disjoint n

def entry (B : Finset (Cyclic p q a b))
    (H : Cyclic p q a b → Cyclic p q a b → Finset (Fin a))
    (G : Cyclic p q a b → Cyclic p q a b → Finset (Fin b))
    (u v : ℕ) (x : Cyclic p q a b) :=
  box {x} {x} B H G u v

def pack (P Q : ι → Finset (Cyclic p q a b))
    (H : Cyclic p q a b → Cyclic p q a b → Finset (Fin a))
    (G : Cyclic p q a b → Cyclic p q a b → Finset (Fin b))
    (u v : ℕ) (i : ι) :=
  box (P i) (P i) (Q i) H G u v

def Closes (h : Primes p q) (A B : Finset (Cyclic p q a b)) (e : Bool)
    (P Q : ι → Finset (Cyclic p q a b))
    (H : Cyclic p q a b → Cyclic p q a b → Finset (Fin a))
    (G : Cyclic p q a b → Cyclic p q a b → Finset (Fin b))
    (u v : ℕ) (I : Finset ι) :=
  Program (p^a*q^b) A B e (lettersP h) (lettersQ h)
    (I.val.map (pack P Q H G u v)) ((I.biUnion P).val.map (entry B H G u v))

theorem Closes.union [DecidableEq ι] {I J : Finset ι}
    (left : Closes h A B e P Q H G u v I) (right : Closes h A B e P Q H G u v J)
    (dj : Disjoint I J) (rows : Disjoint (I.biUnion P) (J.biUnion P)) :
    Closes h A B e P Q H G u v (I ∪ J) := by
  rw [Closes,split_inputs _ dj,union_biUnion,split_inputs _ rows]
  exact sum_program left right

theorem LastStage.one (w : LastStage h A B e P Q) (s : (P i).card=1) :
    Closes h A B e P Q H G u v {i} := by
  obtain ⟨x,ex⟩ := card_eq_one.mp s
  rw [Closes,Finset.singleton_val,Multiset.map_singleton,Finset.singleton_biUnion,ex,
    Finset.singleton_val,Multiset.map_singleton,pack,w.whole s,ex]
  exact .id _

end OrderFour.Terminal
