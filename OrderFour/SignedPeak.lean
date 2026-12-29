import OrderFour.Peaks
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N p q : ℕ} {R : Finset (ZMod N)}
variable {d : ZMod N → Fin p} {s : ZMod N → Fin q} {v : ZMod N → ℤ}

variable {w : ZMod N → ℤ}


theorem sign_peak (hp : 2<p) (hq : 2<q) (odd : R.card%2=1)
    (sv : ∀ x, v x=1 ∨ v x= -1) (sw : ∀ x, w x=1 ∨ w x= -1)
    (plain : ∀ x ∈ R, ∀ z ∈ R, v x=v z → w x=w z)
    (first : EqualCounts R d v) (second : EqualCounts R s w)
    (invis : ∀ x ∈ R, ∀ z ∈ R, d x≠d z → s x≠s z → v x=v z) :
    OnePeak R d ∧ (ActiveSign R v → ¬Balanced R d ∧ ¬Balanced R s) := by
  by_cases active : ActiveSign R v
  case neg =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<R.card by omega)
    have same : ∀ z ∈ R, v z=v x := by
      intro z hz;by_contra bad;exact active ⟨z,hz,x,hx,bad⟩
    have b := equal_plain first (a:=v x) (by have := sv x;omega) same
    let i : Fin p := ⟨0,by omega⟩
    refine ⟨⟨i,counts R d i,0,le_rfl,fun k => ?_⟩,fun h => (active h).elim⟩
    simp only [counts,b k i,ite_self,add_zero]
  let U := R.filter fun x => v x=1
  let V := R.filter fun x => v x≠1
  have un : R=U ∪ V := (filter_union_filter_not_eq _ _).symm
  have dis : Disjoint U V := disjoint_left.mpr fun _ h k => (mem_filter.mp k).2 (mem_filter.mp h).2
  have us (x) (hx : x ∈ U) := (mem_filter.mp hx).2
  have vs (x) (hx : x ∈ V) := (sv x).resolve_left (mem_filter.mp hx).2
  have nums := congrArg Finset.card un
  rw [card_union_of_disjoint dis] at nums
  obtain ⟨S,T,a,sg,split,dj,large,l,r⟩ :
      ∃ S T : Finset (ZMod N), ∃ a : ℤ, (a=1 ∨ a= -1) ∧ R=S ∪ T ∧ Disjoint S T ∧
        T.card<S.card ∧ (∀ x ∈ S, v x=a) ∧ ∀ x ∈ T, v x= -a := by
    by_cases h : V.card<U.card
    · exact ⟨U,V,1,Or.inl rfl,un,dis,h,us,vs⟩
    exact ⟨V,U,-1,Or.inr rfl,un.trans (union_comm _ _),dis.symm,
      by omega,vs,fun x hx => by rw [us x hx,neg_neg]⟩
  have sub : S ⊆ R := by rw [split];exact subset_union_left
  have sub' : T ⊆ R := by rw [split];exact subset_union_right
  have gap : a≠0 := by omega
  have n := congrArg Finset.card split
  rw [card_union_of_disjoint dj] at n
  have non : T.Nonempty := by
    by_contra no
    have eq : R=S := by simpa only [not_nonempty_iff_eq_empty.mp no,union_empty] using split
    obtain ⟨x,hx,z,hz,ne⟩ := active
    rw [eq] at hx hz
    exact ne ((l _ hx).trans (l _ hz).symm)
  have letters := majority_full dj split gap l r large first
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by omega)
  have move : ∃ z ∈ S, ∃ u ∈ S, s z≠s u := by
    by_contra! no
    have small := minority (by omega : 1<q) s w sw odd second sub
      (fun _ hy => no _ hy x hx)
      (fun _ hy => plain _ (sub hy) _ (sub hx) ((l _ hy).trans (l _ hx).symm))
    omega
  obtain ⟨i,whereAt⟩ := minority_place hp letters non move (by
    intro u hu z hz du
    by_contra ne
    have eq := invis _ (sub hu) _ (sub' hz) du ne
    rw [l _ hu,r _ hz] at eq
    omega)
  have tot (k) : counts R d k = counts S d k+counts T d k := by
    unfold counts
    rw [split,filter_union,card_union_of_disjoint
      (dj.mono (filter_subset _ _) (filter_subset _ _)),Nat.cast_add]
  have eq (k) : counts S d k-counts T d k=counts S d i-counts T d i := by
    have f (j) : (∑ x ∈ R with d x=j, v x)=(counts S d j-counts T d j)*a := by
      apply sign_total (dj.mono (filter_subset _ _) (filter_subset _ _))
      · rw [split,filter_union]
      · exact fun _ hx => l _ (mem_filter.mp hx).1
      · exact fun _ hx => r _ (mem_filter.mp hx).1
    apply mul_right_cancel₀ gap
    rw [← f,← f,first k i]
  have place (j) : counts T d j = if j=i then (T.card:ℤ) else 0 := by
    unfold counts
    split
    next h => rw [h,filter_true_of_mem whereAt]
    next h =>
      rw [filter_eq_empty_iff.mpr (fun _ ht e => h (e.symm.trans (whereAt _ ht))),
        card_empty,Int.natCast_zero]
  have formula (k) : counts R d k=counts S d i-counts T d i+(if k=i then 2*(T.card:ℤ) else 0) := by
    have e := eq k
    rw [tot k]
    by_cases m : k=i
    · subst k;simp only [place,if_true];ring
    have z := place k
    rw [if_neg m] at z ⊢
    omega
  refine ⟨⟨i,_,_,by omega,formula⟩,fun _ => ⟨?_,?_⟩⟩
  · intro b
    obtain ⟨j,ne,_⟩ := outside_letter hp i i
    have e : counts R d j=counts R d i := by unfold counts;rw [b j i]
    rw [formula j,formula i,if_neg ne,if_pos rfl] at e
    have := card_pos.mpr non
    omega
  · intro b
    obtain ⟨j,ne,_⟩ := outside_letter hp i i
    obtain ⟨u,hu,du⟩ := letters j
    obtain ⟨z,hz,dz⟩ := letters i
    have mv : ∃ a ∈ R, ∃ c ∈ R, d a≠d c :=
      ⟨u,sub hu,z,sub hz,by rw [du,dz];exact ne⟩
    obtain ⟨a,ha,c,hc,ac,ns,diff⟩ := detect_uniform (by omega : 1<p) hq b mv sv first active
    exact diff (invis a ha c hc ac ns)

end OrderFour.Advance
