import OrderFour.Atoms
import Mathlib.Data.Fintype.EquivFin

/- All-depth consistency and explicit witnesses for the stopping model.
The streams have a letter after every prefix, including padded tails. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Atoms
open Histories Finset
open scoped Classical

variable {p q : ℕ} {X Y : Type*} [Fintype X]

theorem bucket_sum (α : X → Stream p) (β : X → Stream q) (a : Word p) (b : Word q) :
    (∑ i : Fin p, (bucket α β (i::a) b).card) = (bucket α β a b).card := by
  let key (x : X) := α x a.length
  have mp : Set.MapsTo key ↑(bucket α β a b) (↑(univ : Finset (Fin p))) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise mp]
  refine sum_congr rfl fun i _ => congrArg Finset.card ?_
  ext x
  simp only [memBucket,mem_filter,fits_cons,key,and_assoc,and_comm]

theorem bucket_swap (α : X → Stream p) (β : X → Stream q) (a : Word p) (b : Word q) :
    bucket α β a b = bucket β α b a := by
  ext x
  rw [memBucket,memBucket,and_comm]

theorem root_bucket (α : X → Stream p) (β : X → Stream q) : bucket α β [] [] = univ := by
  ext x
  simp [memBucket,Fits,prefixOf]

def pointTree (s : Stream p) : Conditional p where
  count := fun a => if Fits a s then 1 else 0
  step := by
    intro w
    refine Or.inr ⟨s w.length,fun i => ?_⟩
    rw [fits_cons]
    by_cases h : s w.length = i <;> simp [h]

def pointSample (α : X → Stream p) (β : X → Stream q) :
    Samples p [] 0 (fun a => (bucket α β a []).card) where
  size := Fintype.card X
  tree := fun i => pointTree (α ((Fintype.equivFin X).symm i))
  copies := 1
  cop := Nat.coprime_one_right _
  total := by intro i; simp [pointTree,digits,Fits,prefixOf]
  reproduce := by
    intro w _
    have hw : bucket α β w [] = univ.filter (fun x => Fits w (α x)) := by
      ext x
      rw [memBucket,mem_filter]
      simp [Fits,prefixOf]
    rw [one_mul,hw]
    have e := Equiv.sum_comp (Fintype.equivFin X).symm
      (fun x => if Fits w (α x) then (1:ℕ) else 0)
    refine e.trans ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

private theorem root_axis (α : X → Stream p) (β : X → Stream q) :
    Axis p q 0 (fun a b => (bucket α β a b).card)
      (fun a b => a=[] ∧ b=[]) := by
  refine ⟨?_,bucket_sum α β,?_,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact le_rfl
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨pointSample α β⟩
  · rintro _ _ _ _ _ ⟨rfl,rfl⟩ h
    have := h.length_le
    simp at this

theorem singletonReadings (hp : 2 ≤ p) (hq : 4 < q) (cop : Nat.Coprime p q)
    (α : X → Stream p) (β : X → Stream q) {k : ℕ} (hk : 0 < k) (small : k ≤ 2)
    (size : Fintype.card X = k) :
    Readings p q 0 0 k (fun i j => (bucket α β i j).card) (fun i j => i=[] ∧ j=[]) := by
  refine ⟨hp,hq,hk,small,cop,root_axis α β,?_,?_⟩
  · have eq : (fun j i => (bucket α β i j).card) =
        (fun j i => (bucket β α j i).card) :=
      funext fun j => funext fun i => congrArg Finset.card (bucket_swap α β i j)
    rw [eq,show (fun (b : Trace q) (a : Trace p) => a=[] ∧ b=[]) =
        (fun b a => b=[] ∧ a=[]) from funext fun b => funext fun a => propext and_comm]
    exact root_axis β α
  · rintro _ _ ⟨rfl,rfl⟩
    simp [show (digits ([] : Trace p)) = [] from rfl,
      show (digits ([] : Trace q)) = [] from rfl,root_bucket,size]

def rootModel (hp : 2 ≤ p) (hq : 4 < q) (cop : Nat.Coprime p q)
    (α : X → Stream p) (β : X → Stream q) (size : Fintype.card X = 2) :
    Model p q 0 0 (fun (_ : Y) (_ : X) => univ) where
  α := α
  β := β
  a := fun _ _ => []
  b := fun _ _ => []
  H := fun i j => i=[] ∧ j=[]
  data := singletonReadings hp hq cop α β (by decide) le_rfl size
  reached := fun _ _ => ⟨rfl,rfl⟩
  own := fun _ _ => mem_univ _
  flat := fun _ _ _ _ => rfl
  whole := fun _ _ => (root_bucket α β).symm

theorem inhabited_model :
    Nonempty (Model 3 5 0 0 (fun (_ : Bool) (_ : Bool) => univ)) :=
  ⟨rootModel (by decide) (by decide) (by decide) (fun _ _ => 0) (fun _ _ => 0)
    (by decide)⟩

end OrderFour.Atoms
