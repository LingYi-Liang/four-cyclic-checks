import OrderFour.Marks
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

/-- The record of a single binary change. Occurrences will be
indexed by positions in a list, so equal geometric data can recur. -/
structure Visit (p q a b M : ℕ) (A B : Finset (ZMod N)) (e : Bool) where
  change : Change M A B e
  r : ℕ
  s : ℕ
  u : ℕ
  v : ℕ
  place : Gate p q a b M A B change.rows change.cols e change.rg change.cg r s u v

abbrev Log (p q a b M : ℕ) (A B : Finset (ZMod N)) (e : Bool) :=
  List (Visit p q a b M A B e)

def note (h : Gate p q a b M A B D W e f g r s u v) (d : Bool) :
    Visit p q a b M A B e := ⟨⟨D,W,f,g,d,h.step⟩,r,s,u,v,h⟩

def Visit.turn (env : Setting p q a b M A B) (v : Visit p q a b M A B e) :
    Visit p q a b M B A e := note (v.place.flip env) v.change.split

def Visit.flip (v : Visit p q a b M A B e) : Visit q p b a M A B e :=
  note v.place.exchange v.change.split

/-- Final digit selections impose a condition on each odd step.
The list records only the binary changes. -/
inductive Signed (M : ℕ) (A B : Finset (ZMod N)) (e : Bool)
    (π : ZMod N →+* ZMod (p^a)) (ρ : ZMod N →+* ZMod (q^b))
    (H : Marks N a) (G : Marks N b) :
    Finset (ZMod N) → Finset (ZMod N) → Finset (Place N) → Finset (Place N) →
    Log p q a b M A B e → Prop
  | skipL {x y : Place N} (h : Bypass p q a b A B e x y)
      (off : Signal H x.row.l false x.row.pts x.col.pts) :
      Signed M A B e π ρ H G x.row.pts x.col.pts {x} {y} []
  | skipR {x y : Place N} (h : Bypass q p b a A B e x y)
      (off : Signal G x.row.l false x.row.pts x.col.pts) :
      Signed M A B e π ρ H G x.row.pts x.col.pts {x.swap} {y.swap} []
  | left {D W R T : Finset (ZMod N)} {j : Fin a} {s v : ℕ}
      (h : StripMove q b M A B D W R T e π j s v)
      (on : Signal H j.rev.val true R T) :
      Signed M A B e π ρ H G R T (family (colStrip D W R T π j s v))
        (family (rowStrip D W R T π j s v)) []
  | right {D W R T : Finset (ZMod N)} {k : Fin b} {s v : ℕ}
      (h : StripMove p a M A B D W R T e ρ k s v)
      (on : Signal G k.rev.val true R T) :
      Signed M A B e π ρ H G R T (exchange (family (colStrip D W R T ρ k s v)))
        (exchange (family (rowStrip D W R T ρ k s v))) []
  | cut {D W : Finset (ZMod N)} {f g : ZMod N → Bool} {r s u v : ℕ}
      (h : Gate p q a b M A B D W e f g r s u v) :
      Signed M A B e π ρ H G D W (family (colGate D W g r s u v))
        (family (rowGate D W f r s u v)) [note h true]
  | restore {D W : Finset (ZMod N)} {f g : ZMod N → Bool} {r s u v : ℕ}
      (h : Gate p q a b M A B D W e f g r s u v) :
      Signed M A B e π ρ H G D W (family (rowGate D W f r s u v))
        (family (colGate D W g r s u v)) [note h false]

variable {L : Log p q a b M A B e}

theorem Signed.action (h : Signed M A B e π ρ H G R T U V L) :
    Action M A B e π ρ R T U V := by
  cases h with
  | skipL h _ => exact .skipL h
  | skipR h _ => exact .skipR h
  | left h _ => exact .left h
  | right h _ => exact .right h
  | cut h => exact .cut h
  | restore h => exact .restore h

end OrderFour.Process
