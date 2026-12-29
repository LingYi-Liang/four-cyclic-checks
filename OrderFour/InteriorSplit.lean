import OrderFour.Interior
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
include t

theorem Interior.ann (hx : x ∈ D) (hz : z ∈ D)
    (v : (y.val : ZMod (index p q j k))=w.val) :
    (↑M:ZMod N) ∣ (x-z)*(y-w) := by
  rw [ZMod.natCast_eq_natCast_iff] at v
  have u := v.of_dvd (Nat.dvd_mul_right (p^(j.val+1)) (q^(k.val+1)))
  have r := v.of_dvd (Nat.dvd_mul_left (q^(k.val+1)) (p^(j.val+1)))
  have left : Same p (j.val+1) y w := same_from_digits π j.isLt
    (from_mod (((cast_residue π _ j.isLt y).symm.trans u).trans (cast_residue π _ j.isLt w)))
  have right : Same q (k.val+1) y w := same_from_digits ρ k.isLt
    (from_mod (((cast_residue ρ _ k.isLt y).symm.trans r).trans (cast_residue ρ _ k.isLt w)))
  obtain ⟨a,b⟩ := t.parent hx hz
  rw [t.size,Nat.cast_mul]
  apply ((t.cop.pow _ _).cast (R:=ZMod N)).mul_dvd
  · rw [Nat.cast_pow];exact a.product left (by rw [Fin.val_rev];omega)
  · rw [Nat.cast_pow];exact b.product right (by rw [Fin.val_rev];omega)

theorem Interior.relative (gi : sameGroup t.dep j k D i) :
    RankOne (vertical M e) (P i) (Q i) := by
  apply (rank_iff t.eq t.odd e ?_).mp (t.partition.sat i).rank
  exact fun _ hx _ hz _ hy _ hw => t.ann (gi.2.2 hx) (gi.2.2 hz)
    ((t.address gi hy).trans (t.address gi hw).symm)

theorem Interior.split (gi : sameGroup t.dep j k D i) (pi : P i=D)
    (gm : sameGroup t.dep j k D m) (pm : P m=D)
    (eq : t.key i=t.key m) (ne : i≠m) :
    ∃ r s, Changes.Switch M A B e D (Q i ∪ Q m) r s ∧
      Changes.half (Q i ∪ Q m) s false=Q i ∧ Changes.half (Q i ∪ Q m) s true=Q m ∧
      Q i ∪ Q m=B.filter (fun y => (y.val:ZMod (index p q j k))=t.key i) := by
  have a := t.partition.sat i
  have b := t.partition.sat m
  obtain ⟨x,hx⟩ := a.nr
  have sk : x ∈ P m := by rw [pm,← pi]; exact hx
  have dj := t.partition.disjoint_on_row hx sk ne
  rw [pi] at a
  rw [pm] at b
  have label_of (y) (hy : y ∈ Q i ∪ Q m) : (y.val:ZMod (index p q j k))=t.key i :=
    (mem_union.mp hy).elim (t.address gi) (fun s => (t.address gm s).trans eq.symm)
  obtain ⟨r,s,gate,fst,snd⟩ := preliminary t.sp t.eq t.odd a b dj
    (fun _ hx _ hz _ hy _ hw => t.ann hx hz ((label_of _ hy).trans (label_of _ hw).symm))
  refine ⟨r,s,gate,fst,snd,?_⟩
  ext y
  rw [mem_filter]
  constructor
  · exact fun u => ⟨union_subset a.cols b.cols u,label_of y u⟩
  · intro u
    have h : f i ∈ Q i ∪ Q m := mem_union_left _ (t.repr i)
    exact complete_label t.sp t.eq t.odd t.two gate u.1 h
      (fun _ hx _ hz => t.ann hx hz (u.2.trans (label_of _ h).symm))

theorem Interior.odd_full (gi : sameGroup t.dep j k D i)
    (odd : (P i).card%2=1) (hy : y ∈ B) (lab : (y.val:ZMod (index p q j k))=t.key i) :
    y ∈ Q i := by
  by_contra no
  have zero := (t.partition.sat i).outside (deformed t.sp t.eq e) (t.repr i) hy no
  have ev := sign_even (sign_on_prefix t.eq t.odd e (t.partition.sat i).nr
    (u:=y) (v:=f i) (fun _ hx _ hz => t.ann (gi.2.2 hx) (gi.2.2 hz) lab)) zero
  omega

theorem Interior.separate (red : t.Reduced) (gi : sameGroup t.dep j k D i)
    (gm : sameGroup t.dep j k D m) (eq : t.key i=t.key m)
    (hx : x ∈ P i) (hz : x ∈ P m) : i=m := by
  by_contra ne
  have dj := disjoint_left.mp (t.partition.disjoint_on_row hx hz ne)
  rcases t.shape i gi with o|u
  · exact dj (t.odd_full gi o ((t.partition.sat m).cols (t.repr m)) eq.symm) (t.repr m)
  rcases t.shape m gm with o|v
  · exact dj (t.repr i) (t.odd_full gm o ((t.partition.sat i).cols (t.repr i)) eq)
  exact ne (red i gi u m gm v eq)

end OrderFour.Advance
