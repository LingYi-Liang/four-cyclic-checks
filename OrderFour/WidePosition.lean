import OrderFour.OppositePosition
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}


variable (t : Interior M A B D e P Q f π ρ j k)






variable {t}

variable [Fintype ι] {u : Fin p} {s : Fin q} (c : Corners t i u s)




variable {v : Fin p} {w' : Fin q} {g : ManyColours t i}


variable (a0 : OpenCorner g m u v s w')
include a0

theorem OpenCorner.no_wide (pr : Primes p q) (mono : ¬mixedColours t m)
    (wide : 2<(palette t.eq (Q m)).card) :
    Saturated A B (twisted (shearPhase e)) (D \ P m) (Q m) := by
  by_contra miss
  obtain ⟨r,hr,b,hb,dx⟩ := a0.another mono
  obtain ⟨x,hx,z,_,joint,same⟩ := a0.outside_pair pr mono wide
  have sub := a0.group.2.2
  have fill {l : ι} (gl : sameGroup t.dep j k D l) (sz : D.card=2*(P l).card)
      (lx : x ∈ P l) : P l=D \ P m := by
    have out : x ∉ P m := (mem_sdiff.mp hx).2
    have size : (P m).card=(P l).card := by have := a0.half;omega
    have no : Disjoint (P l) (P m) := by
      apply disjoint_left.mpr
      intro w lw mw
      have le : P m ⊆ P l := by
        intro y hy
        have eq : colour t.eq y=colour t.eq w := by
          by_contra ne
          exact mono ⟨y,hy,w,mw,ne⟩
        exact (t.saturated_colour gl (sub hy)).mpr (by rw [eq];exact mem_image_of_mem _ lw)
      exact out (by rw [eq_of_subset_of_card_le le size.ge];exact lx)
    apply eq_of_subset_of_card_le
    · exact fun _ ly => mem_sdiff.mpr ⟨gl.2.2 ly,disjoint_left.mp no ly⟩
    rw [card_sdiff_of_subset sub]; omega
  have alone (l) (gl : sameGroup t.dep j k D l) (lab : t.key l=t.key m) : x ∉ P l := by
    intro lx
    have other : OpenCorner g l u v s w' :=
      ⟨gl,lab.trans a0.key,a0.blank,a0.across,a0.along⟩
    have e := fill gl other.half lx
    have col := Interior.same_columns gl a0.group other.sm a0.sm lab
    have sl := t.partition.sat l
    rw [e,col] at sl
    exact miss sl
  obtain ⟨l,other,lx,_⟩ := a0.other joint same alone
  have pm := fill other.group other.half lx
  have mix : mixedColours t l := ⟨r,pm ▸ hr,b,pm ▸ hb,dx⟩
  obtain ⟨⟨n,_,pn,qn⟩,_⟩ := other.mixed pr mix
  rw [pm,Finset.sdiff_sdiff_eq_self sub] at pn
  obtain ⟨y,hy,w,hw,pair,eq⟩ := a0.witness
  have zero := a0.none_across pair eq hy hw
  have gy := pair.hx
  have ny : y ∈ P n := by rw [pn];exact hy
  have nw : w ∈ P n := by rw [pn];exact hw
  have gn := t.rel gy pair.left pair.right ny nw
  have label : t.key n=location t i v w' := by
    have h := t.address other.group (show f n ∈ Q l by rw [← qn];exact t.repr n)
    exact h.trans other.key
  rw [← label,t.single g.reduced gy pair.left pair.right gn ny,same_weight t ny nw eq] at zero
  have pos := card_pos.mpr (t.partition.sat n).nt
  omega

theorem OpenCorner.small_columns (small : (palette t.eq (Q m)).card≤2) :
    Saturated A B (twisted (shearPhase e)) (D \ P m) (Q m) := by
  let sat := t.partition.sat m
  obtain ⟨y,hy⟩ := sat.nt
  let V := (Q m).filter fun z => colour t.eq z=colour t.eq y
  let W := (Q m).filter fun z => ¬colour t.eq z=colour t.eq y
  have un : Q m=V ∪ W := (filter_union_filter_not_eq _ _).symm
  have dj : Disjoint V W :=
    disjoint_left.mpr fun _ u v => (mem_filter.mp v).2 (mem_filter.mp u).2
  have same : ∀ x ∈ W, ∀ z ∈ W, colour t.eq x=colour t.eq z := by
    intro x hx z hz
    obtain ⟨mx,m⟩ := mem_filter.mp hx
    obtain ⟨mz,n⟩ := mem_filter.mp hz
    exact ((cover_two hy mx (Ne.symm m) small z mz).resolve_left n).symm
  have v0 : RankOne (twisted (shearPhase e)) D V :=
    constant_colour t.eq t.odd e
      (fun _ hx _ hz => (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
      (fun _ hx _ hz _ hy _ hw => t.divisor a0.group hx hz (mem_filter.mp hy).1 (mem_filter.mp hw).1)
  have v1 : RankOne (twisted (shearPhase e)) D W :=
    constant_colour t.eq t.odd e same
      (fun _ hx _ hz _ hy _ hw => t.divisor a0.group hx hz (mem_filter.mp hy).1 (mem_filter.mp hw).1)
  exact (Rect.recover (Pairing.signed t.sp t.eq e) sat t.sub a0.group.2.2 a0.half un dj v0 v1).2.2

theorem OpenCorner.restorable (pr : Primes p q) :
    (∃ n, sameGroup t.dep j k D n ∧ P n=D \ P m ∧ Q n=Q m) ∧ ∃ r s, Changes.Switch M A B e D (Q m) r s ∧
      Changes.half D r false=P m ∧ Changes.half D r true=D \ P m := by
  by_cases pair : mixedColours t m
  · exact a0.mixed pr pair
  apply a0.recover pr
  rcases Nat.lt_or_ge 2 (palette t.eq (Q m)).card with big|small
  · exact a0.no_wide pr pair big
  exact a0.small_columns small

end OrderFour.Advance
