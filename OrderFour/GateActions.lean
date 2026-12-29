import OrderFour.StripActions
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {d : Wing N} {j k : Place N}
variable {S U V Z : Finset (Place N)}
variable {f g : ZMod N → Bool}

/-- A switch with actual whole row and column parents at
complementary depths. -/
structure Gate (p q a b M : ℕ) (A B D W : Finset (ZMod N)) (e : Bool)
    (f g : ZMod N → Bool) (r s u v : ℕ) : Prop where
  row : Root p q r s A D
  col : Root p q u v B W
  left : r+u=a
  right : s+v=b
  step : Switch M A B e D W f g

def colGate (D W : Finset (ZMod N)) (g : ZMod N → Bool) (r s u v : ℕ) :=
  verticalFamily ⟨r,s,D,D⟩ u v (fun _ => W) W g

def rowGate (D W : Finset (ZMod N)) (f : ZMod N → Bool) (r s u v : ℕ) :=
  horizontalFamily ⟨u,v,W,W⟩ r s (fun _ => D) D f

variable (gate : Gate p q a b M A B D W e f g r s u v)

include gate

theorem Gate.flip (env : Setting p q a b M A B) :
    Gate p q a b M B A W D e g f u v r s :=
  ⟨gate.col,gate.row,(Nat.add_comm _ _).trans gate.left,
    (Nat.add_comm _ _).trans gate.right,gate.step.reverse env.sp env.eq⟩

theorem Gate.col_inj : Function.Injective (colGate D W g r s u v) :=
  vertical_inj _ _ _ _ (fun i => (gate.step.cols i).nt)

theorem Gate.row_inj : Function.Injective (rowGate D W f r s u v) :=
  horizontal_inj _ _ _ _ (fun i => (gate.step.rows i).nr)

theorem Gate.cols :
    SectionAt p q a b A B e D W (family (colGate D W g r s u v)) :=
  column_section (d:=⟨r,s,D,D⟩) (roots:=fun _ => W) (f:=g) (u:=u) (v:=v)
    ⟨Subset.rfl,gate.row⟩ (fun _ => ⟨filter_subset _ _,gate.col⟩) gate.left gate.right gate.step.cols

theorem Gate.rows :
    SectionAt p q a b A B e D W (family (rowGate D W f r s u v)) :=
  row_section (d:=⟨u,v,W,W⟩) (roots:=fun _ => D) (f:=f) (u:=r) (v:=s)
    ⟨Subset.rfl,gate.col⟩ (fun _ => ⟨filter_subset _ _,gate.row⟩) gate.left gate.right gate.step.rows

theorem Gate.exchange :
    Gate q p b a M A B D W e f g s r v u :=
  ⟨gate.row.exchange,gate.col.exchange,gate.right,gate.left,gate.step⟩

omit gate in
theorem Gate.from_both
    (h : Root p q r s A D) (h' : Root p q u v B W)
    (step : Switch M A B e D W f g) :
    Gate p q (r+u) (s+v) M A B D W e f g r s u v := ⟨h,h',rfl,rfl,step⟩

end OrderFour.Process
