import OrderFour.HalfUniform
import OrderFour.OutsideCross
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
variable [Fintype ι] {u : Fin p} {s : Fin q}
open Changes
variable (g : ManyColours t i)

variable {L H : ZMod (index p q j k)} {l n o : ι} {g : ManyColours t i}
variable {p' q' : ℕ} {α : ZMod N → Fin p'} {β : ZMod N → Fin q'}
variable {x' z' : ZMod N}
variable (c : EmptyComparison g l n L H)

structure Fork (t : Interior M A B D e P Q f π ρ j k) (x z x' z' : ZMod N) : Prop where
  left : Joint t x z
  right : Joint t x' z'
  matchX : colour t.eq x=colour t.eq x'
  first : colour t.eq x≠colour t.eq z
  second : colour t.eq x'≠colour t.eq z'
  third : colour t.eq z≠colour t.eq z'

def Twin (t : Interior M A B D e P Q f π ρ j k) (l n : ι) :=
  ∃ x z x' z', Fork t x z x' z' ∧
    contrast M e x z (f l)≠contrast M e x z (f n) ∧
    contrast M e x' z' (f l)≠contrast M e x' z' (f n)

omit [Fintype ι] in
theorem Fork.invert (d : Fork t x z x' z') : Fork t x' z' x z :=
  ⟨d.right,d.left,d.matchX.symm,d.second,d.first,d.third.symm⟩

omit [Fintype ι] in
theorem Fork.decoder (d : Fork t x z x' z')
    (a : contrast M e x z y=contrast M e x z w)
    (b : contrast M e x' z' y=contrast M e x' z' w) :
    colour t.eq y=colour t.eq w := by
  have h : contrast M e x z' y=contrast M e x z' w := by
    unfold contrast
    rw [same_sign t.eq e d.matchX,same_sign t.eq e d.matchX]
    exact b
  exact three_labels t.eq t.odd d.first (fun h => d.second (d.matchX.symm.trans h)) d.third a h

omit [Fintype ι] in
theorem Fork.shares (d : Fork t x z x' z') (a : HalfWave t m L x z)
    (b : HalfWave t o H x' z') : x ∈ P o ∧ z ∉ P o ∧ P m≠P o := by
  have hx : x ∈ P o := (t.saturated_colour b.group d.left.hx).mpr
    (mem_image.mpr ⟨x',b.hx,d.matchX.symm⟩)
  have hz : z ∉ P o := by
    intro mem
    rcases cover_two b.hx b.hz b.diff (t.proper b.group b.proper).2 z mem with h|h
    · exact d.first (d.matchX.trans h.symm)
    exact d.third h
  exact ⟨hx,hz,fun e => hz (e ▸ a.hz)⟩

include c

theorem EmptyComparison.opposite_halves (d : Twin t l n) :
    ∃ m o x z x' z', Fork t x z x' z' ∧
      Identified t m l n L x z ∧ Identified t o n l H x' z' := by
  obtain ⟨x,z,x',z',h,u,v⟩ := d
  rcases c.obtain_wave ⟨h.left,h.first,u⟩ with ⟨m,a⟩|⟨m,a⟩ <;>
    rcases c.obtain_wave ⟨h.right,h.second,v⟩ with ⟨o,b⟩|⟨o,b⟩
  · obtain ⟨hx,_,ne⟩ := h.shares a.1 b.1
    exact (ne (congrArg P (t.separate g.reduced a.1.group b.1.group
      (a.1.pos.trans b.1.pos.symm) a.1.hx hx))).elim
  · exact ⟨_,_,_,_,_,_,h,a,b⟩
  · exact ⟨_,_,_,_,_,_,h.invert,b,a⟩
  obtain ⟨hx,_,ne⟩ := h.shares a.1 b.1
  exact (ne (congrArg P (t.separate g.reduced a.1.group b.1.group
    (a.1.pos.trans b.1.pos.symm) a.1.hx hx))).elim

end OrderFour.Advance
