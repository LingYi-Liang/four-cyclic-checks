import OrderFour.Concentration
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Finset
open scoped Classical
variable {q : ℕ}

variable [NeZero q] {a : Counts} {f : Groups q} {b : Fin q → Counts}
variable (step : Release a b f) (inv : Invariant a) (current : Live a (f 0))

include step inv current

theorem empty_release (off : vanished f) {i} (point : Focus a b i) :
    Invariant (b i) ∧ Live (b i) (pool f) := by
  have rest (j) (ne : j≠i) : (b j).l2=0 := by
    have pos := (step.nn j).2.2.2.2.1
    by_contra nz
    have hj : (b j).l2>0 := by omega
    have sep : TwoSep b := ⟨i,j,ne.symm,Or.inl (by rw [point.d];exact inv.positive),hj⟩
    have ht := hj.trans_le step.part
    obtain ⟨l,m,v⟩ := current.t ht
    obtain ⟨z,hz⟩ := other_digit step.big 0
    have t := step.second sep z l m
    have gone (k) : T (f z) k=0 := by simp only [T,off z hz,add_zero,sub_zero]
    rw [gone,gone] at t
    omega
  have eq := step.l2.symm.trans (collected (fun j => (b j).l2) i rest)
  rw [vanish_pool off]
  exact ⟨point.keep inv (by rw [eq]),current.e,current.o,fun h => current.t (eq ▸ h)⟩

theorem concentrated_release {i} (point : Focus a b i) :
    Invariant (b i) ∧ Live (b i) (pool f) := by
  by_cases off : vanished f
  · exact empty_release step inv current off point
  unfold vanished at off
  push Not at off
  obtain ⟨z,nz,w,c,positive⟩ := off
  have hit : newColumn f z w c := ⟨nz,positive⟩
  have mono := point.unique_colour step inv hit
  obtain ⟨par,sep,active⟩ := point.off_counts step inv hit
  have inc := step.second sep
  obtain ⟨l,r⟩ := preserve_vectors step.odd mono inc current.e current.o
  exact ⟨point.keep inv par,l,r,fun _ => persist_T inc (current.t active)⟩

theorem Release.move :
    Winner b f ∨ ∃ i, Invariant (b i) ∧ Live (b i) (pool f) := by
  by_cases sep : OddSep b
  · by_cases fixed : ∀ i j, (b i).h1=(b j).h1
    · exact Or.inr ⟨0,step.uniform inv current sep fixed 0⟩
    push Not at fixed
    exact Or.inl (step.winner current sep fixed)
  obtain ⟨i,h1,h2,l1,l3,rest⟩ := step.concentrated inv sep
  exact Or.inr ⟨i,concentrated_release step inv current ⟨h1,h2,l1,l3,rest⟩⟩

omit inv current in
theorem Release.persist (win : Winner b f) :
    ∃ i j, ((b i).h0-(b i).l2)-((b j).h0-(b j).l2)=(b i).h1-(b j).h1 ∧
      (b i).h1≠(b j).h1 := by
  obtain ⟨_,⟨z,w,c,hit,col⟩,i,j,ne⟩ := win
  have h := ((step.column _ _ _ hit i j).odd col).1
  simp only [delta] at h
  exact ⟨i,j,by omega,ne⟩

end OrderFour.Ternary
