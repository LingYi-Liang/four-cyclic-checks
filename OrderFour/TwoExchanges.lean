import OrderFour.CrossedSupports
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


variable {l n : ι} (hp : 2<p) (hq : 2<q)


open Changes

def Exchange (t : Interior M A B D e P Q f π ρ j k) (L : ZMod (index p q j k)) :=
  ∃ l n, sameGroup t.dep j k D l ∧ sameGroup t.dep j k D n ∧
    t.key l=L ∧ t.key n=L ∧ Q l=Q n ∧
    ∃ r b, Switch M A B e D (Q l) r b ∧ half D r false=P l ∧ half D r true=P n

omit [Fintype ι] in
theorem join_across (red : t.Reduced) (gi : sameGroup t.dep j k D i)
    (gl : sameGroup t.dep j k D l) (gn : sameGroup t.dep j k D n)
    (hl : P l≠D) (hn : P n≠D) (le : P l≠P i) (ne : P n≠P i)
    (ls : (P l).card=(P i).card) (ns : (P n).card=(P i).card)
    (hx : x ∈ P i) (hz : z ∈ P i) (diff : colour t.eq x≠colour t.eq z)
    (lx : x ∈ P l) (nz : z ∈ P n) {L : ZMod (index p q j k)}
    (ol : t.key l=L) (on : t.key n=L) :
    D.card=2*(P i).card ∧ Exchange t L := by
  have lab := ol.trans on.symm
  have dis : Disjoint (P l) (P n) := by
    apply disjoint_left.mpr
    intro a la na
    have same := t.separate red gl gn lab la na
    have lz : z ∈ P l := by rw [same];exact nz
    have col := cover_two lx lz diff (t.proper gl hl).2
    apply le
    exact eq_of_subset_of_card_le (fun u hu =>
      (t.saturated_colour gi (gl.2.2 hu)).mpr (by
        rcases col u hu with h|h
        · rw [h];exact mem_image_of_mem _ hx
        · rw [h];exact mem_image_of_mem _ hz)) ls.ge
  have parent := two_exhaust gi gl gn hx hz diff lx nz le ne ls ns dis
  have width := Interior.same_columns gl gn hl hn lab
  have comp : D \ P l=P n := by
    rw [parent]
    ext a
    rw [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun h => ⟨Or.inr h,fun m => disjoint_left.mp dis m h⟩⟩
  have right := t.partition.sat n
  rw [← width,← comp] at right
  obtain ⟨r,b,gate,fst,snd⟩ := reverse_split t.sp t.eq t.odd gl.2.2 (t.partition.sat l)
    right (fun _ hx _ hz _ hy _ hw => t.divisor gl hx hz hy hw)
  refine ⟨?_,l,n,gl,gn,ol,on,width,r,b,gate,fst,snd.trans comp⟩
  rw [parent,card_union_of_disjoint dis,ls,ns,two_mul]

include c hp hq in
theorem Corners.exchange (g : OppositeBlocks t i) :
    D.card=2*(P i).card ∧ Exchange t (location t i u 0) ∧ Exchange t (location t i 0 s) := by
  have ⟨a,b⟩ := g.rich c hp hq
  have hx := g.data.hx
  have hz := g.data.hz
  obtain ⟨l,r,gl,gr,el,er,lx,rl,sl⟩ := c.equal_size hp hq hx hz g.diff a
  obtain ⟨n,m,gn,gm,en,em,nz,mn,sn⟩ := c.equal_size hp hq hz hx g.diff.symm b
  have left := join_across c.red c.group gl gn
    (c.none _ gl _ _ el) (c.none _ gn _ _ en)
    (c.missP l gl el) (c.missP n gn en) sl sn hx hz g.diff lx nz el en
  have right := join_across c.red c.group gr gm
    (c.none _ gr _ _ er) (c.none _ gm _ _ em)
    (c.missQ r gr er) (c.missQ m gm em)
    (by rw [← rl];exact sl) (by rw [← mn];exact sn) hx hz g.diff
    (by rw [← rl];exact lx) (by rw [← mn];exact nz) er em
  exact ⟨left.1,left.2,right.2⟩

end OrderFour.Advance
