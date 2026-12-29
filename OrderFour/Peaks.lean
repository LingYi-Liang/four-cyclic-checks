import OrderFour.NonemptyBlock
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N p q : ℕ} {R : Finset (ZMod N)}
variable {d : ZMod N → Fin p} {s : ZMod N → Fin q} {v : ZMod N → ℤ}

variable {w : ZMod N → ℤ}

def counts (R : Finset (ZMod N)) (d : ZMod N → Fin p) (i : Fin p) : ℤ :=
  ((R.filter fun x => d x=i).card:ℤ)

def OnePeak (R : Finset (ZMod N)) (d : ZMod N → Fin p) :=
  ∃ i : Fin p, ∃ a b : ℤ, 0≤b ∧ ∀ j, counts R d j=a+(if j=i then b else 0)

def ActiveSign (R : Finset (ZMod N)) (v : ZMod N → ℤ) :=
  ∃ x ∈ R, ∃ y ∈ R, v x≠v y

theorem signed_total (h : EqualCounts R d v) (i : Fin p) :
    ∑ y ∈ R, v y = (p:ℤ)*∑ y ∈ R with d y=i, v y := by
  rw [← sum_fiberwise R d v,sum_congr rfl (fun k _ => h k i),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem sign_total {S T : Finset (ZMod N)} (dis : Disjoint S T)
    (un : R=S ∪ T) {a : ℤ} (sa : ∀ x ∈ S, v x=a) (ta : ∀ x ∈ T, v x= -a) :
    (∑ x ∈ R, v x) = ((S.card:ℤ)-T.card)*a := by
  rw [un,sum_union dis]
  have l : ∑ x ∈ S, v x=(S.card:ℤ)*a := by
    rw [← nsmul_eq_mul,← sum_const];exact sum_congr rfl sa
  have r : ∑ x ∈ T, v x=(T.card:ℤ)* -a := by
    rw [← nsmul_eq_mul,← sum_const];exact sum_congr rfl ta
  rw [l,r];ring

theorem majority_full {S T : Finset (ZMod N)}
    (dis : Disjoint S T) (un : R=S ∪ T) {a : ℤ} (ne : a≠0)
    (sa : ∀ x ∈ S, v x=a) (ta : ∀ x ∈ T, v x= -a)
    (large : T.card<S.card) (signed : EqualCounts R d v) (i : Fin p) :
    ∃ x ∈ S, d x=i := by
  have t := signed_total signed i
  rw [sign_total dis un sa ta] at t
  have part : (∑ x ∈ R with d x=i, v x)=(counts S d i-counts T d i)*a := by
    apply sign_total (dis.mono (filter_subset _ _) (filter_subset _ _))
    · rw [un,filter_union]
    · exact fun x hx => sa x (mem_filter.mp hx).1
    · exact fun x hx => ta x (mem_filter.mp hx).1
  rw [part,← mul_assoc] at t
  have eq := mul_right_cancel₀ ne t
  by_contra! no
  have none : counts S d i=0 := by
    rw [counts,filter_eq_empty_iff.mpr no,card_empty,Int.natCast_zero]
  rw [none] at eq
  have neg : (p:ℤ)*(0-counts T d i)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) (by unfold counts;omega)
  omega

theorem outside_letter (hp : 2<p) (a b : Fin p) : ∃ i, i≠a ∧ i≠b := by
  obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset (Fin p)).card<(univ : Finset (Fin p)).card by
      rw [card_univ,Fintype.card_fin];exact lt_of_le_of_lt card_le_two hp)
  exact ⟨i,by simpa using out⟩

theorem minority_place {S T : Finset (ZMod N)} (hp : 2<p)
    (full : ∀ i, ∃ x ∈ S, d x=i) (tn : T.Nonempty)
    (varies : ∃ x ∈ S, ∃ z ∈ S, s x≠s z)
    (no : ∀ x ∈ S, ∀ z ∈ T, d x≠d z → s x=s z) :
    ∃ i, ∀ z ∈ T, d z=i := by
  obtain ⟨y,hy⟩ := tn
  have fixed (z) (hz : z ∈ T) : s z=s y := by
    obtain ⟨i,a,b⟩ := outside_letter hp (d z) (d y)
    obtain ⟨x,hx,e⟩ := full i
    exact (no _ hx _ hz (e ▸ a)).symm.trans (no _ hx _ hy (e ▸ b))
  obtain ⟨x,hx,z,hz,diff⟩ := varies
  have all (w) (hw : w ∈ S) (ne : s w≠s y) : ∀ u ∈ T, d u=d w := by
    intro u hu
    by_contra n
    exact ne ((no _ hw _ hu (Ne.symm n)).trans (fixed _ hu))
  by_cases a : s x=s y
  · exact ⟨_,all z hz (fun t => diff (a.trans t.symm))⟩
  exact ⟨_,all x hx a⟩

end OrderFour.Advance
