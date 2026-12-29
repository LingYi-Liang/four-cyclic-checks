import OrderFour.OppositeSigns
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



open Changes

variable (g : ManyColours t i)


variable {g} (blocks : DoublePattern g) (opposite : Opposite g) {l n : ι}

include blocks opposite in
omit [Fintype ι] in
theorem Opposite.uniform_p (pr : Primes p q) (pair : Joint t x z)
    (ne : colour t.eq x≠colour t.eq z) :
    Balanced D (fun x => digitsOf π x j.rev.val) := by
  have qflat := opposite.uniform_q blocks pr pair ne
  obtain ⟨a,b,d,equal⟩ := repeat_bool pr.odd g.row
  obtain ⟨k0,ek⟩ := onto_bool blocks.cols (g.row b)
  obtain ⟨l,gl,pl,el⟩ := g.point a k0 (equal.trans ek.symm)
  obtain ⟨n,gn,pn,en⟩ := g.point b k0 ek.symm
  have adj := t.near_p (Subset.refl D) (y:=f l) (w:=f n) el en d
  have comp := relative_counts t (show x ∈ P l by rw [pl];exact pair.hx)
    (show x ∈ P n by rw [pn];exact pair.hx) pn adj
  by_cases label : colour t.eq (f l)=colour t.eq (f n)
  · exact equal_plain comp one_ne_zero (fun i _ => same_label_score t.eq _ label i)
  obtain ⟨a',ha',b',hb',change⟩ := test_variation t.eq t.odd e g.many label
  have variation : ∃ x ∈ D, ∃ y ∈ D, score e M (f l) (f n) x ≠ score e M (f l) (f n) y :=
    ⟨_,ha',_,hb',fun eq => change ((compare_sign _ _).mpr eq)⟩
  obtain ⟨u,hu,v,hv,dp,dq,diff⟩ :=
    detect_uniform t.hp.one_lt (pr.odd.trans pr.lt) qflat
      ⟨_,pair.hx,_,pair.hz,pair.left⟩ (fun a => score_values M _ a (f l) (f n))
      comp variation
  have same := opposite.same blocks (m:=l) (n:=n) (s:=k0) (w:=k0) ⟨gl,pl,el⟩
    ⟨gn,pn,en⟩ equal (show Joint t u v from ⟨hu,hv,dp,dq⟩)
  exact (diff ((compare_sign _ _).mp same)).elim

omit [Fintype ι] [NeZero p] [NeZero q] [NeZero N] in
theorem moves_in_large {R S : Finset (ZMod N)} {d : ZMod N → Fin p} (hp : 2<p)
    (b : Balanced R d) (sub : S ⊆ R) (non : R.Nonempty) (big : R.card≤2*S.card) :
    ∃ x ∈ S, ∃ y ∈ S, d x≠d y := by
  have pos := card_pos.mpr non
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by omega)
  by_contra! no
  have le := card_le_card (show S ⊆ R.filter (fun y => d y=d x) from
    fun y hy => mem_filter.mpr ⟨sub hy,no _ hy x hx⟩)
  have h := b.copies (d x)
  have mn := Nat.mul_le_mul_right S.card hp
  have mx := Nat.mul_le_mul_left p le
  omega

omit [Fintype ι] [NeZero p] [NeZero q] [NeZero N] in
theorem same_weight_pair {R : Finset (ZMod N)} {d : ZMod N → Fin p} {s : ZMod N → Fin q}
    (hp : 2<p) (hq : 2<q) (b : Balanced R d) (c : Balanced R s)
    (non : R.Nonempty) (f : ZMod N → ℤ) (range : ∀ x, f x=1 ∨ f x= -1) :
    ∃ x ∈ R, ∃ y ∈ R, d x≠d y ∧ s x≠s y ∧ f x=f y := by
  have pick : ∃ S ⊆ R, R.card ≤ 2*S.card ∧ ∀ x ∈ S, ∀ y ∈ S, f x=f y := by
    let L := R.filter (fun x => f x=1)
    let T := R.filter (fun x => f x≠1)
    have n : L.card+T.card=R.card := card_filter_add_card_filter_not _
    by_cases b : R.card≤2*L.card
    · exact ⟨L,filter_subset _ _,b,fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
    exact ⟨T,filter_subset _ _,by omega,fun x hx y hy =>
      ((range x).resolve_left (mem_filter.mp hx).2).trans
      ((range y).resolve_left (mem_filter.mp hy).2).symm⟩
  obtain ⟨S,sub,big,fix⟩ := pick
  obtain ⟨x,hx,y,hy,h⟩ := moves_in_large hp b sub non big
  obtain ⟨z,hz,w,hw,g⟩ := moves_in_large hq c sub non big
  obtain ⟨u,hu,v,hv,i,j⟩ := cross_pair d s x y z w hx hy hz hw h g
  exact ⟨u,sub hu,v,sub hv,i,j,fix _ hu _ hv⟩

end OrderFour.Advance
