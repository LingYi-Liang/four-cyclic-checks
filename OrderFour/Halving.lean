import OrderFour.Partitions

/- The missing *saturated rectangle* in Appendix A.3 is forced by
two rank-one directions on the parent. Its presence as a *state*
is the separate neighbour argument in Geometry. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Rect
open Finset
variable {N : ℕ} {A B R D T V W : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

theorem Flat.ne (f : Flat A B F) (x y : ZMod N) : F x y ≠ 0 := by
  intro e
  have h := f.unit x y
  rw [e,zero_mul] at h
  exact zero_ne_one h

theorem complete_two (f : Flat A B F) (ht : T ⊆ B) (hd : D ⊆ A)
    (ne : B.Nonempty) (twice : D.card*T.card=2*B.card)
    (decomp : T = V ∪ W) (dis : Disjoint V W) (v : RankOne F D V) (w : RankOne F D W) :
    Saturated A B F D V ∧ Saturated A B F D W := by
  subst T
  have hv : V ⊆ B := Subset.trans subset_union_left ht
  have hw : W ⊆ B := Subset.trans subset_union_right ht
  have lv := bound f hd hv v
  have lw := bound f hd hw w
  rw [card_union_of_disjoint dis,mul_add] at twice
  have ev : D.card*V.card=B.card := by omega
  have ew : D.card*W.card=B.card := by omega
  have pv : 0 < D.card*V.card := ev.symm ▸ card_pos.mpr ne
  have pw : 0 < D.card*W.card := ew.symm ▸ card_pos.mpr ne
  have nd := card_pos.mp (Nat.pos_of_mul_pos_right pv)
  exact ⟨⟨hd,hv,nd,card_pos.mp (Nat.pos_of_mul_pos_left pv),v,ev⟩,
    ⟨hd,hw,nd,card_pos.mp (Nat.pos_of_mul_pos_left pw),w,ew⟩⟩

theorem half_opposite (f : Pairing A B F) (r : Saturated A B F R T)
    (sub : R ⊆ D) (decomp : T = V ∪ W) (dis : Disjoint V W)
    (v : Saturated A B F D V) (w : Saturated A B F D W)
    {x z y u} (hx : x ∈ R) (hz : z ∈ D \ R) (hy : y ∈ V) (hu : u ∈ W) :
    F x y * star (F z y) = -(F x u * star (F z u)) := by
  obtain ⟨hzd,hzn⟩ := mem_sdiff.mp hz
  have e := r.restrict_sum f hx (v.rows hzd) (show y ∈ T by
    rw [decomp]; exact mem_union_left _ hy)
  rw [if_neg hzn,decomp,sum_union dis,v.restrict_sum f (sub hx) (v.rows hzd) hy,
    w.restrict_sum f (sub hx) (v.rows hzd) hu,if_pos hzd,if_pos hzd] at e
  have same := Nat.mul_left_cancel (card_pos.mpr v.nr) (v.size.trans w.size.symm)
  rw [same,← mul_add] at e
  have nz : (W.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr w.nt).ne'
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left nz)

theorem remaining_half (f : Pairing A B F) (r : Saturated A B F R T)
    (sub : R ⊆ D) (size : D.card = 2*R.card)
    (decomp : T = V ∪ W) (dis : Disjoint V W)
    (v : Saturated A B F D V) (w : Saturated A B F D W) :
    Saturated A B F (D \ R) T := by
  obtain ⟨x,hx⟩ := r.nr
  have cross {z t y u} (hz : z ∈ D \ R) (ht : t ∈ D \ R) (hy : y ∈ V) (hu : u ∈ W) :
      F z y * F t u = F z u * F t y := by
    have g (l) (hl : l ∈ D \ R) : star (F x y) * F l y = -(star (F x u)*F l u) := by
      have h := congrArg star (half_opposite f r sub decomp dis v w hx hl hy hu)
      simpa only [star_mul,star_star,star_neg,mul_comm (F l y),mul_comm (F l u)] using h
    apply mul_left_cancel₀ (star_ne_zero.mpr (f.row.ne x y))
    calc
      _ = (star (F x y)*F z y)*F t u := by ring
      _ = (star (F x y)*F t y)*F z u := by rw [g _ hz,g _ ht]; ring
      _ = _ := by ring
  have ds : (D \ R).card = R.card := by rw [card_sdiff_of_subset sub]; omega
  refine ⟨Subset.trans sdiff_subset v.rows,r.cols,card_pos.mp (by rw [ds];exact card_pos.mpr r.nr),
    r.nt,?_,by rw [ds,r.size]⟩
  intro z hz t ht y hy u hu
  rw [decomp] at hy hu
  rcases mem_union.mp hy with hy|hy <;> rcases mem_union.mp hu with hu|hu
  · exact v.rank z (mem_sdiff.mp hz).1 t (mem_sdiff.mp ht).1 y hy u hu
  · exact cross hz ht hy hu
  · exact (cross hz ht hu hy).symm
  · exact w.rank z (mem_sdiff.mp hz).1 t (mem_sdiff.mp ht).1 y hy u hu

theorem recover (f : Pairing A B F) (r : Saturated A B F R T) (hd : D ⊆ A)
    (sub : R ⊆ D) (size : D.card = 2*R.card)
    (decomp : T = V ∪ W) (dis : Disjoint V W) (v : RankOne F D V) (w : RankOne F D W) :
    Saturated A B F D V ∧ Saturated A B F D W ∧ Saturated A B F (D \ R) T := by
  obtain ⟨s,t⟩ := complete_two f.row r.cols hd (r.nt.mono r.cols)
    (by rw [size,mul_assoc,r.size]) decomp dis v w
  exact ⟨s,t,remaining_half f r sub size decomp dis s t⟩

end OrderFour.Rect
