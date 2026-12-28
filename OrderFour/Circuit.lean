import OrderFour.FilterKernel

/- A certificate of local filtering operations is a path in the
inductive relation Run. Reindexing and scheduling are implicit in
the multiset representation. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Filtering
open Rect Finset
variable {N : ℕ} {A B : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

def packets {ι : Type} [Fintype ι] (r : ι → Packet N) : Multiset (Packet N) :=
  (univ : Finset ι).val.map r

def gram (F : ZMod N → ZMod N → ℂ) (m : Multiset (Packet N)) :=
  (m.map (kernel F)).sum

theorem packets_sum {ι : Type} [Fintype ι] (r : ι → Packet N) :
    gram F (packets r) = ∑ i, kernel F (r i) := by
  simp only [gram,packets,Multiset.map_map,Function.comp_def]
  rfl

inductive Run (A B : Finset (ZMod N)) (F : ZMod N → ZMod N → ℂ) :
    Multiset (Packet N) → Multiset (Packet N) → Prop
  | unchanged (X) : Run A B F X X
  | disjoint {X Y Z} (d : Run A B F X Y) : Run A B F (X+Z) (Y+Z)
  | trans {X Y Z} (d : Run A B F X Y) (d' : Run A B F Y Z) : Run A B F X Z
  | line {s k : ℕ} (perm : Equiv.Perm (Fin s)) {R : Finset (ZMod N)}
      (S T H : Fin s → Finset (ZMod N))
      (rank : ∀ i, RankOne F R (T i)) (sub : ∀ i, S i ⊆ R)
      (live : ∀ i, H i ⊆ T i) (count : ∀ i, s*(S i).card=R.card) :
      Run A B F (packets (fun i => ⟨R,H i,k⟩))
        (packets (fun i => ⟨S i,H (perm i),s*k⟩))
  | split {R U V C D H : Finset (ZMod N)} {k : ℕ}
      (hu : Saturated A B F R U) (hv : Saturated A B F R V) (sep : Disjoint U V)
      (r : R=C ∪ D) (dis : Disjoint C D) (l : H ⊆ U ∪ V) :
      Run A B F {⟨R,H ∩ U,k⟩,⟨R,H ∩ V,k⟩} {⟨C,H,k⟩,⟨D,H,k⟩}
  | restore {R U V C D H : Finset (ZMod N)} {k : ℕ}
      (hu : Saturated A B F R U) (hv : Saturated A B F R V) (sep : Disjoint U V)
      (r : R=C ∪ D) (dis : Disjoint C D) (l : H ⊆ U ∪ V) :
      Run A B F {⟨C,H,k⟩,⟨D,H,k⟩} {⟨R,H ∩ U,k⟩,⟨R,H ∩ V,k⟩}

theorem Run.invariant {X Y} (d : Run A B F X Y) (f : Flat A B F) :
    gram F X = gram F Y := by
  induction d with
  | unchanged _ => rfl
  | disjoint _ ih => simp only [gram,Multiset.map_add,Multiset.sum_add] at *; rw [ih]
  | trans _ _ ih ih' => exact ih.trans ih'
  | @line s k perm R S T H rank sub live count =>
    rw [packets_sum,packets_sum,
      ← Equiv.sum_comp perm (fun i => kernel F (Packet.mk R (H i) k))]
    exact sum_congr rfl fun i _ =>
      (matched f (rank (perm i)) (sub i) (live (perm i)) s k (count i)).symm
  | split hu hv sep r dis l =>
    simpa [gram] using switch f hu hv sep r dis l _
  | restore hu hv sep r dis l =>
    simpa [gram] using (switch f hu hv sep r dis l _).symm

def start (A B : Finset (ZMod N)) : Multiset (Packet N) :=
  packets fun y : ↥B => ⟨A,{y.val},1⟩

def finish (A : Finset (ZMod N)) (live : ZMod N → Finset (ZMod N)) (k : ℕ) :
    Multiset (Packet N) := packets fun x : ↥A => ⟨{x.val},live x.val,k⟩

theorem initial (f : Pairing A B F) {u : ZMod N} (hu : u ∈ B) (v : ZMod N) :
    gram F (start A B) u v = if u=v then (A.card:ℂ) else 0 := by
  let y : ↥B := ⟨u,hu⟩
  rw [start,packets_sum,Finset.sum_apply,Finset.sum_apply,
    sum_eq_single_of_mem y (mem_univ _)]
  · by_cases e : u=v
    · subst v
      have hh : corr F A u u = A.card := by
        simp only [corr,f.row.unit,sum_const,nsmul_eq_mul,mul_one]
      simp only [kernel,y,mem_singleton,and_self,if_true,hh,
        Nat.cast_one,one_mul]
    · simp [kernel,y,Ne.symm e,e]
  · intro z _ ne
    have h : u ≠ z.val := fun eq => ne (Subtype.ext eq.symm)
    simp [kernel,h]

def restrict (F : ZMod N → ZMod N → ℂ) (live : ZMod N → Finset (ZMod N))
    (x y : ZMod N) := if y ∈ live x then F x y else 0

theorem final_kernel (A : Finset (ZMod N)) (F : ZMod N → ZMod N → ℂ)
    (live : ZMod N → Finset (ZMod N)) (k : ℕ) (u v : ZMod N) :
    gram F (finish A live k) u v =
      (k:ℂ) * ∑ x ∈ A, restrict F live x u * star (restrict F live x v) := by
  rw [finish,packets_sum,Finset.sum_apply,Finset.sum_apply,← sum_coe_sort A,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : u ∈ live i.val <;> by_cases b : v ∈ live i.val <;>
    simp [restrict,kernel,corr,a,b]

theorem Run.orthogonal {live : ZMod N → Finset (ZMod N)} {k : ℕ}
    (d : Run A B F (start A B) (finish A live k)) (f : Pairing A B F)
    (pos : 0 < k) (size : A.card=2*k)
    {u : ZMod N} (hu : u ∈ B) (v : ZMod N) :
    (∑ x ∈ A, restrict F live x u * star (restrict F live x v)) =
      if u=v then (2:ℂ) else 0 := by
  have e := congrFun (congrFun (d.invariant f.row) u) v
  rw [initial f hu,final_kernel,size] at e
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr pos.ne' : (k:ℂ) ≠ 0)
  rw [← e]
  split <;> simp [mul_comm]

end OrderFour.Filtering
