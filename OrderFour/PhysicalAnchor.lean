import OrderFour.CollapsedFace
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}

variable [NeZero q] {u v c d : ℕ}
variable (g : Layout q a b u v c d eq A B D)
variable {i j : Fin 3} {l : Fin 4} {t : Fin q}
include g

theorem Layout.at_one {h : Bool → ℕ} {n : ℕ} (z : ZMod n) (i : Bool)
    (key : ∀ x ∈ D, (x.val:ZMod n)=z ↔ atNode q r (h i) x) :
    population eq D z=fun k => ∑ j, cellCounts (six eq D q u r (h i)) j k := by
  funext k
  simp_rw [← g.cards]
  rw [byColour_left eq D q u r 0 (h i) k]
  unfold population byColour
  congr 2
  ext x
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro hx
  rw [key _ hx,markedBox,boxAt,and_iff_right (g.row hx).1]

theorem Layout.at_anchor {h : Bool → ℕ} (row : siblings q (r+1) h)
    (lo : v≤r) (hi : r<b)
    (left : atNode 3 (c+1) (child 3 c 0 (g.tag i)) y)
    (dig : Differ q (b-(r+1)) y w)
    (color : colour eq y=(l.val:ZMod 4)) (mem : w ∈ g.packet j) :
    AtAnchor q eq D (y-w) (fun o => six eq D q u (r+1) (h o)) i l j := by
  obtain ⟨⟨right,_⟩,col⟩ := g.anchors _ _ mem
  refine ⟨?_,?_⟩
  · rw [map_sub,color,col,code,Nat.cast_sub (show j.val≤l.val+4 by omega),
      Nat.cast_add,show ((4:ℕ):ZMod 4)=0 from ZMod.natCast_self 4,add_zero]
  have sp := g.split3
  have cop := g.primes.pq
  split
  next same =>
    subst j
    obtain ⟨m,le,size⟩ := vague_order g.primes.left g.primes.right cop g.size
      (show c+1≤a by omega) (by omega) (left.same right) dig
    rw [show b-(b-(r+1))=r+1 by omega] at size
    obtain ⟨line,step,key,alt⟩ := collapsed_face cop size row
      (D:=D) (fun _ hx => (g.row hx).1.before (by omega))
    exact ⟨line,step,fun i => g.at_one _ i (key i),alt⟩
  next diff =>
    have d3 := child_differ left right (fun e => diff (g.tag.injective e))
    have size := diff_order g.primes.left g.primes.right cop g.size
      (show c<a by omega) (by omega) d3 dig
    rw [show b-(b-(r+1))=r+1 by omega,show a-c=u+1 by omega] at size
    obtain ⟨face,law⟩ := crt_face (N:=N) cop size (siblings.kids 0 (id : Fin 3 → Fin 3)) row
    exact ⟨face,fun i z => (box_population (eq:=eq) (A:=D) (law z i)).trans (g.cards _ _ z)⟩

theorem Layout.released {r : ℕ} (lo : v≤r) (hi : r<b)
    (new : newColumn (g.groups (b-(r+1))) t i l)
    (h : Bool → ℕ) (step : siblings q (r+1) h) :
    ∃ y ∈ B, ∀ j : Fin 3, ∃ V,
      Saturated A B (fun x y => ZMod.stdAddChar (x*y)) D V ∧ y ∉ V ∧
      ∃ w ∈ V, AtAnchor q eq D (y-w) (fun o => six eq D q u (r+1) (h o)) i l j := by
  obtain ⟨y,hy,left,yd,co⟩ := g.found new
  have sp := g.splitQ
  have diff (j : Fin 3) (w) (hw : w ∈ g.packet j) : Differ q (b-(r+1)) y w := by
    have p := (g.anchors j w hw).1.2.before (show b-(r+1)+1 ≤ d+1 by omega)
    rw [← child_zero (p:=q) (b-(r+1))] at p
    exact child_differ yd p new.1
  refine ⟨y,hy,fun j => ?_⟩
  obtain ⟨w,hw⟩ := (g.sat j).nt
  exact ⟨g.packet j,g.sat j,fun k => (diff _ _ k).ne rfl,w,hw,
    g.at_anchor step lo hi left (diff j w hw) co hw⟩

end OrderFour.Ternary
