import OrderFour.FullSheet
import OrderFour.DoubleLines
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

/-- A forced pair of colours, at an actual state of the current partition. -/
structure HalfWave (t : Interior M A B D e P Q f π ρ j k) (m : ι)
    (L : ZMod (index p q j k)) (x z : ZMod N) : Prop where
  group : sameGroup t.dep j k D m
  pos : t.key m=L
  size : D.card=2*(P m).card
  hx : x ∈ P m
  hz : z ∈ P m
  diff : colour t.eq x≠colour t.eq z

variable (w0 : HalfWave t m L x z)
include w0

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem HalfWave.proper : P m≠D := by
  intro bad
  have sz := w0.size
  rw [← bad] at sz
  have := card_pos.mpr (t.partition.sat m).nr
  omega

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem HalfWave.split :
    ∃ r b, Switch M A B e D (Q m) r b ∧ half D r false=P m ∧ half D r true=D \ P m := by
  have ann := fun a ha b hb y hy w hw => t.divisor w0.group (x:=a) (z:=b) (y:=y) (w:=w)
    ha hb hy hw
  have extra := (two_direction_recovery t.eq t.odd t.sp (t.partition.sat m) t.sub
    w0.group.2.2 w0.size ⟨x,w0.hx,z,w0.hz,w0.diff⟩ ann).1
  exact reverse_split t.sp t.eq t.odd w0.group.2.2 (t.partition.sat m) extra ann

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem HalfWave.two_labels : ∃ a ∈ Q m, ∃ b ∈ Q m, colour t.eq a≠colour t.eq b := by
  obtain ⟨r,b,gate,_⟩ := w0.split
  obtain ⟨u,hu⟩ := (gate.cols false).nt
  obtain ⟨v,hv⟩ := (gate.cols true).nt
  obtain ⟨mu,eu⟩ := mem_filter.mp hu
  obtain ⟨mv,ev⟩ := mem_filter.mp hv
  refine ⟨u,mu,v,mv,fun h => ?_⟩
  have k := (gate.reverse t.sp t.eq).same_colour t.sp.symm t.eq t.odd mu mv h
  rw [eu,ev] at k
  contradiction

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem HalfWave.tone {u v : ZMod N} (hu : u ∈ Q m) (hv : v ∈ Q m) :
    contrast M e x z u=contrast M e x z v := by
  have h := (on_label t.eq t.odd e (t.divisor w0.group (w0.group.2.2 w0.hx)
    (w0.group.2.2 w0.hz) hu hv)).mp
      ((t.partition.sat m).rank x w0.hx z w0.hz u hu v hv)
  exact (vertical_cross t.eq t.odd e _ _ _ _).mp h

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem HalfWave.label (same : contrast M e x z (f m)=contrast M e x z y) :
    colour t.eq y ∈ palette t.eq (Q m) := by
  by_contra bad
  obtain ⟨a,ha,b,hb,ne⟩ := w0.two_labels
  have nf (u) (hu : u ∈ Q m) : colour t.eq u≠colour t.eq y :=
    fun eq => bad (mem_image.mpr ⟨u,hu,eq⟩)
  exact w0.diff (three_tones t.eq t.odd ne (nf _ ha) (nf _ hb) (w0.tone ha hb)
    ((w0.tone ha (t.repr _)).trans same))

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem HalfWave.exterior (absent : colour t.eq w ∉ palette t.eq (Q m))
    (matching : colour t.eq y ∈ palette t.eq (Q m))
    {u v : ZMod N} (hu : u ∈ D \ P m) (hv : v ∈ D \ P m)
    (diff : colour t.eq u ≠ colour t.eq v) :
    contrast M e u v y≠contrast M e u v w := by
  obtain ⟨r,s,gate,_,h⟩ := w0.split
  have sat := gate.rows true
  rw [h] at sat
  have tone (a b) (ha : a ∈ Q m) (hb : b ∈ Q m) : contrast M e u v a=contrast M e u v b :=
    (vertical_cross t.eq t.odd e _ _ _ _).mp ((on_label t.eq t.odd e
      (t.divisor w0.group (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 ha hb)).mp
        (sat.rank u hu v hv a ha b hb))
  obtain ⟨a,ha,b,hb,ne⟩ := w0.two_labels
  obtain ⟨c,hc,eq⟩ := mem_image.mp matching
  have k : contrast M e u v c=contrast M e u v y :=
    (compare_sign _ _).mpr ((same_label_score t.eq e eq _).trans (same_label_score t.eq e eq _).symm)
  have nf (t' : ZMod N) (ht : t' ∈ Q m) : colour t.eq t'≠colour t.eq w :=
    fun e => absent (mem_image.mpr ⟨t',ht,e⟩)
  intro bad
  exact diff (three_tones t.eq t.odd ne (nf _ ha) (nf _ hb) (tone _ _ ha hb)
    ((tone _ _ ha hc).trans (k.trans bad)))

end OrderFour.Advance
