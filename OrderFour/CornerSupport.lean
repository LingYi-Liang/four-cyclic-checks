import OrderFour.Corners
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

def Rich (t : Interior M A B D e P Q f π ρ j k) (i : ι) (x : ZMod N) :=
  Balanced (inBlock t i x) (fun a => digitsOf π a j.rev.val) ∧
  Balanced (inBlock t i x) (fun a => digitsOf ρ a k.rev.val)

def Varied (t : Interior M A B D e P Q f π ρ j k) (i : ι) (x : ZMod N) :=
  ∃ a ∈ inBlock t i x, ∃ b ∈ inBlock t i x, digitsOf π a j.rev.val≠digitsOf π b j.rev.val ∧
    digitsOf ρ a k.rev.val≠digitsOf ρ b k.rev.val

include c

theorem Corners.supplied (hx : x ∈ P i) (varies : Varied t i x) :
    ∃ a b, sameGroup t.dep j k D a ∧ sameGroup t.dep j k D b ∧
      t.key a=location t i u 0 ∧ t.key b=location t i 0 s ∧
      x ∈ P a ∧ x ∈ P b ∧ (Q a).card+(Q b).card=2*(Q i).card := by
  obtain ⟨y,hy,w,hw,l,r⟩ := varies
  obtain ⟨my,cy⟩ := mem_filter.mp hy
  obtain ⟨mw,cw⟩ := mem_filter.mp hw
  have eq := cy.trans cw.symm
  have sum := c.sum my mw l r eq
  have div : (Q i).card%4=2 := by
    have num := t.two
    rw [← (t.partition.sat i).size,Nat.mul_mod] at num
    have odd := (t.proper c.group c.proper).1
    rcases show (P i).card%4=1 ∨ (P i).card%4=3 by omega with a|a <;> rw [a] at num <;> omega
  have get (a : ι) (g : sameGroup t.dep j k D a) (h : y ∈ P a) : x ∈ P a := by
    apply (t.saturated_colour g (c.group.2.2 hx)).mpr
    rw [← cy];exact mem_image_of_mem _ h
  have entry := proper_entry c.red c.none (c.group.2.2 my) l r eq
  rcases entry u 0 with h|⟨a,ga,ea,ha,sa,ra⟩ <;>
    rcases entry 0 s with v|⟨b,gb,eb,hb,sb,rb⟩
  · omega
  · omega
  · omega
  exact ⟨a,b,ga,gb,ea,eb,get a ga ha,get b gb hb,by omega⟩

theorem Corners.uniform (hx : x ∈ P i) (hz : z ∈ P i) (ne : colour t.eq x≠colour t.eq z)
    (varies : Varied t i x) : Rich t i x ∧ Rich t i z := by
  obtain ⟨a,b,ga,gb,ea,eb,ha,hb,_⟩ := c.supplied hx varies
  have home : t.key i=location t i 0 0 := by simp [location]
  have one := t.near_p c.group.2.2 (y:=f a) (w:=f i) ea home c.left
  have two := t.near_q c.group.2.2 (y:=f b) (w:=f i) eb home c.right
  have pm := proper_uniform c.group ga c.proper (c.none a ga _ _ ea)
    (c.missP a ga ea).symm hx hz ne ha one
  have qm := proper_uniform c.group gb c.proper (c.none b gb _ _ eb)
    (c.missQ b gb eb).symm hx hz ne hb two
  exact ⟨⟨pm.1,qm.1⟩,⟨pm.2,qm.2⟩⟩

omit c [Fintype ι] in
theorem outside (hx : x ∈ P i) (h : Rich t i x) (hp : 2<p) (hq : 2<q) (y : ZMod N) :
    ∃ a ∈ inBlock t i x, digitsOf π a j.rev.val≠digitsOf π y j.rev.val ∧
      digitsOf ρ a k.rev.val≠digitsOf ρ y k.rev.val := by
  let C := inBlock t i x
  let r := fun a => digitsOf π a j.rev.val
  let s := fun a => digitsOf ρ a k.rev.val
  let L := C.filter fun a => r a=r y
  let R := C.filter fun a => s a=s y
  by_contra! no
  have sub : C ⊆ L ∪ R := by
    intro a ha
    by_cases v : r a=r y
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,v⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,no _ ha v⟩)
  have l : 3*L.card≤C.card := le_trans (Nat.mul_le_mul_right _ hp) (h.1.copies (r y)).ge
  have rr : 3*R.card≤C.card := le_trans (Nat.mul_le_mul_right _ hq) (h.2.copies (s y)).ge
  have non := card_pos.mpr (show C.Nonempty from ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
  have mass := (card_le_card sub).trans (card_union_le L R)
  omega

end OrderFour.Advance
