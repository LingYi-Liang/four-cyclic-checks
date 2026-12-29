import OrderFour.EmptyFirst
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}

variable [NeZero q] {u v c d : ℕ}
variable (g : Layout q a b u v c d eq A B D)

variable {m l : ℤ}
def Layout.width : ℤ := (g.packet 0).card

include g

theorem Layout.width_at (i : Fin 3) : ((g.packet i).card:ℤ)=g.width := by
  exact congrArg Nat.cast (Nat.mul_left_cancel (card_pos.mpr (g.sat 0).nr)
    ((g.sat i).size.trans (g.sat 0).size.symm))

theorem Layout.zero_cell (pd : 0<m) (pl : 0<l)
    (cnt : six eq D q u v 0=⟨m+l,m,m,l,l,l⟩) (i : Fin 3) :
    B.filter (boxAt q (c+1) (d+1) (child 3 c 0 (g.tag i)) 0)=g.packet i := by
  ext x
  rw [mem_filter]
  exact ⟨fun h => g.initial_packet pd pl cnt h.1 h.2,
    fun e => ⟨(g.sat i).cols e,(g.anchors i x e).1⟩⟩

theorem Layout.list_seed (pd : 0<m) (pl : 0<l)
    (cnt : six eq D q u v 0=⟨m+l,m,m,l,l,l⟩) :
    g.listed (d+1)=labels g.width := by
  funext i k
  have filt : (B.filter (fun x => markedBox eq q (c+1) (d+1) (child 3 c 0 (g.tag i)) 0 k x))=
      (g.packet i).filter (fun _ => i.val=k.val) := by
    ext x
    rw [mem_filter,mem_filter,markedBox,← and_assoc,← mem_filter,g.zero_cell pd pl cnt]
    apply and_congr_right
    intro hx
    rw [(g.anchors i x hx).2,ZMod.val_natCast_of_lt (show i.val<4 by omega)]
  unfold Layout.listed byColour labels
  rw [filt]
  by_cases e : i.val=k.val
  · simpa [e] using g.width_at i
  simp [e]

theorem Layout.start_gap (pd : 0<m) (pl : 0<l)
    (res : (3*m+4*l)%4=2) (cnt : six eq D q u v 0=⟨m+l,m,m,l,l,l⟩) :
    gapAt B q c d 0 g.second=3*g.width := by
  have one (i : Fin 3) : totalAt B q (c+1) (d+1) (child 3 c 0 i) 0=g.width := by
    obtain ⟨j,rfl⟩ := g.tag.surjective i
    change ((B.filter (boxAt q (c+1) (d+1) (child 3 c 0 (g.tag j)) 0)).card:ℤ)=_
    rw [g.zero_cell pd pl cnt,g.width_at]
  have two (i : Fin 3) :
      totalAt B q (c+1) (d+1) (child 3 c 0 i) (child q d 0 g.second)=0 := by
    obtain ⟨j,rfl⟩ := g.tag.surjective i
    by_contra n
    obtain ⟨x,hx,ex⟩ := total_member n
    let k : Fin 4 := ⟨(colour eq x).val,(colour eq x).val_lt⟩
    have pos : 0<g.groups d g.second j k := Int.natCast_pos.mpr
      (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,ex,rfl⟩⟩)
    have nz : g.second≠0 := fun e => by have p : (1:ℕ)=0 := congrArg Fin.val e;omega
    exact pos.ne' (g.no_near pd pl res cnt g.second nz j k)
  rw [gapAt,← total_left,← total_left]
  simp only [one,two,Fin.sum_univ_three]
  ring

end OrderFour.Ternary
