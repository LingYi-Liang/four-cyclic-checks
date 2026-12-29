import OrderFour.BackTape
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {S U V Z : Finset (Place N)}
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {i : Fin p}
variable {ρ : ZMod N →+* ZMod (q^b)} {k : Fin b}
variable {f g : ZMod N → Bool}
variable (env : Setting p q a b M A B)
variable {H H' : Marks N a} {G G' : Marks N b}
variable {L K J : Log p q a b M A B e}

def before (H : Marks N a) (r : ℕ) : Marks N a :=
  fun x y => (Pure.flip (H x y)).filter fun i => i.rev.val<r

def ink (p q : ℕ) (H : Marks N a) (G : Marks N b) (z : Place N) : Box N a b :=
  box z.row.parent z.row.pts z.col.pts (before H z.row.l) (before G z.row.r)
    (z.col.pts.card.factorization p) (z.col.pts.card.factorization q)

def paint (p q : ℕ) (H : Marks N a) (G : Marks N b) (S : Finset (Place N)) :=
  S.val.map (ink p q H G)

omit [NeZero N] [NeZero p] [NeZero q]

theorem before_full (H : Marks N a) (x y) : before H a x y=Pure.flip (H x y) := by
  ext i
  rw [before,mem_filter,and_iff_left i.rev.isLt]

theorem before_none (H : Marks N a) : before H 0=fun _ _ => ∅ := by
  funext x y
  ext i
  simp [before]

theorem Signal.stay (m : Signal H r false R T) (hx : x ∈ R) (hy : y ∈ T) :
    before H r x y=before H (r+1) x y := by
  ext i
  simp only [before,mem_filter,Pure.mem_flip]
  by_cases h : i.rev.val=r
  · have := m _ hx _ hy _ h
    simp [this]
  rw [show i.rev.val < r+1 ↔ i.rev.val<r from by omega]

theorem Signal.mark (m : Signal H j.rev.val true R T) (hx : x ∈ R) (hy : y ∈ T) :
    insert j (before H j.rev.val x y)=before H (j.rev.val+1) x y := by
  ext i
  simp only [before,mem_filter,Pure.mem_flip,mem_insert]
  by_cases h : i.rev.val=j.rev.val
  · have eq : i=j := by
      have k := congrArg Fin.rev (Fin.ext h)
      simpa using k
    subst i
    simp [(m _ hx _ hy _ rfl).mpr rfl]
  have d : i≠j := fun e => h (congrArg _ (congrArg Fin.rev e))
  rw [or_iff_right d,show i.rev.val<j.rev.val+1 ↔ i.rev.val<j.rev.val from by omega]

theorem split_positions (H : Marks N a) (l : r+u=a) (x y : ZMod N) :
    H x y=Pure.flip (before H r x y) ∪ before (backward H) u y x := by
  ext i
  simp only [Pure.mem_flip,mem_union,before,backward,mem_filter,Fin.rev_rev,Fin.val_rev]
  by_cases hi : i ∈ H x y
  · simp only [hi,true_and,true_iff];omega
  simp [hi]

theorem paint_start (p q : ℕ) (H : Marks N a) (G : Marks N b) :
    paint p q H G (origin p q a b A B)=source A B a b := by
  rw [paint,origin,family_map (begin_inj p q a b A B)]
  unfold source batch
  congr 1
  funext y
  simp [beginAt,ink,before_none]

theorem paint_join (ds : Disjoint U V) :
    paint p q H G (U ∪ V)=paint p q H G U + paint p q H G V := by
  unfold paint
  rw [← disjUnion_eq_union U V ds,Finset.disjUnion_val,Multiset.map_add]

theorem paint_split (sub : U ⊆ S) :
    paint p q H G S=paint p q H G U + paint p q H G (S \ U) := by
  have t := paint_join (p:=p) (q:=q) (H:=H) (G:=G)
    (show Disjoint U (S \ U) from disjoint_left.mpr fun _ h n => (mem_sdiff.mp n).2 h)
  rwa [union_sdiff_of_subset sub] at t

theorem paint_one (p q : ℕ) (H : Marks N a) (G : Marks N b) (x) :
    paint p q H G {x}={ink p q H G x} := by simp [paint]

end OrderFour.Process
