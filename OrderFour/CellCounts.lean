import OrderFour.Face
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

open Rect Contrast
variable {N M p a b : ℕ} [NeZero N] {A B : Finset (ZMod N)} {d : ZMod N}


variable {n : ℕ} [NeZero n]

def population (eq : N=4*M) (B : Finset (ZMod N)) (x : ZMod n) (k : Fin 4) : ℤ :=
  ((B.filter (fun y => (y.val:ZMod n)=x ∧ (colour eq y).val=k.val)).card:ℤ)

def combine (k : ZMod 4) (b : Bool) (c : Fin 4 → ℤ) :=
  ∑ r, c r * component b ((r.val:ZMod 4)*k)

def cellCounts (v : Counts) (i : Fin 3) (r : Fin 4) :=
  if i.val=0 then
    if r.val=0 then v.h0 else if r.val=1 then v.l1 else if r.val=2 then v.l2 else v.l3
  else if r.val=0 then (if i.val=1 then v.h1 else v.h2) else 0

omit [NeZero N] [NeZero n] in
theorem tally_signed (eq : N=4*M) (b : Bool) (x : ZMod n) :
    signed B eq b d x=combine (colour eq d) b (population eq B x) := by
  let C := B.filter fun y => (y.val:ZMod n)=x
  let tag := fun y => (⟨(colour eq y).val,(colour eq y).val_lt⟩ : Fin 4)
  have key (i) : population eq B x i = ((C.filter fun y => tag y=i).card:ℤ) := by
    unfold C population
    rw [filter_filter]
    have h (y) : tag y=i ↔ (colour eq y).val=i.val := Fin.ext_iff
    simp only [h]
  rw [signed,← sum_fiberwise C tag,combine]
  refine sum_congr rfl fun i _ => ?_
  rw [key,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun y hy => ?_
  rw [← (mem_filter.mp hy).2]
  unfold mark tag
  rw [ZMod.natCast_zmod_val]

omit [NeZero N] [NeZero n] in
theorem combine_entry (v : Counts) (i : Fin 3) (k : ZMod 4) (b : Bool) :
    combine k b (cellCounts v i)=entry v k b i := by
  rw [combine,Fin.sum_univ_four]
  norm_num [cellCounts,central,entry]
  split_ifs <;> ring

omit [NeZero N] [NeZero n] in
theorem combine_total (v : Counts) (k : ZMod 4) (b : Bool) :
    combine k b (fun c => ∑ j, cellCounts v j c) = ∑ i, entry v k b i := by
  simp_rw [← combine_entry]
  unfold combine
  simp only [sum_mul];rw [sum_comm]

omit [NeZero N] [NeZero n] in
theorem component_vectors (C : Fin 4 → ℤ) :
    combine 1 false C=C 0-C 2 ∧ combine 1 true C=C 1-C 3 ∧
    combine 2 false C=C 0+C 2-C 1-C 3 ∧
    combine 3 false C=C 0-C 2 ∧ combine 3 true C= -(C 1-C 3) ∧
    combine 0 false C=C 0+C 1+C 2+C 3 := by
  simp only [combine,Fin.sum_univ_four,
    show component false ((((0 : Fin 4).val:ℕ):ZMod 4)*1)=1 by decide,
    show component false ((((1 : Fin 4).val:ℕ):ZMod 4)*1)=0 by decide,
    show component false ((((2 : Fin 4).val:ℕ):ZMod 4)*1)= -1 by decide,
    show component false ((((3 : Fin 4).val:ℕ):ZMod 4)*1)=0 by decide,
    show component true ((((0 : Fin 4).val:ℕ):ZMod 4)*1)=0 by decide,
    show component true ((((1 : Fin 4).val:ℕ):ZMod 4)*1)=1 by decide,
    show component true ((((2 : Fin 4).val:ℕ):ZMod 4)*1)=0 by decide,
    show component true ((((3 : Fin 4).val:ℕ):ZMod 4)*1)= -1 by decide,
    show component false ((((0 : Fin 4).val:ℕ):ZMod 4)*2)=1 by decide,
    show component false ((((1 : Fin 4).val:ℕ):ZMod 4)*2)= -1 by decide,
    show component false ((((2 : Fin 4).val:ℕ):ZMod 4)*2)=1 by decide,
    show component false ((((3 : Fin 4).val:ℕ):ZMod 4)*2)= -1 by decide,
    show component false ((((0 : Fin 4).val:ℕ):ZMod 4)*3)=1 by decide,
    show component false ((((1 : Fin 4).val:ℕ):ZMod 4)*3)=0 by decide,
    show component false ((((2 : Fin 4).val:ℕ):ZMod 4)*3)= -1 by decide,
    show component false ((((3 : Fin 4).val:ℕ):ZMod 4)*3)=0 by decide,
    show component true ((((0 : Fin 4).val:ℕ):ZMod 4)*3)=0 by decide,
    show component true ((((1 : Fin 4).val:ℕ):ZMod 4)*3)= -1 by decide,
    show component true ((((2 : Fin 4).val:ℕ):ZMod 4)*3)=0 by decide,
    show component true ((((3 : Fin 4).val:ℕ):ZMod 4)*3)=1 by decide,
    show component false ((((0 : Fin 4).val:ℕ):ZMod 4)*0)=1 by decide,
    show component false ((((1 : Fin 4).val:ℕ):ZMod 4)*0)=1 by decide,
    show component false ((((2 : Fin 4).val:ℕ):ZMod 4)*0)=1 by decide,
    show component false ((((3 : Fin 4).val:ℕ):ZMod 4)*0)=1 by decide]
  omega

end OrderFour.Ternary
