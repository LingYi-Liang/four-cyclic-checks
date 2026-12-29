import OrderFour.OriginColumns
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}

variable [NeZero q] {u v c d : ℕ}
variable (g : Layout q a b u v c d eq A B D)
variable (t : Stem q b v) (s : Stem 3 a u) (i j : Fin q)

include g

theorem Layout.turn_mass (lt : t.r<b) (le : u<a) :
    drift eq D t i j (Stem.start le) =
      ((g.forward.counts (g.forward.next t i)).h0-(g.forward.counts (g.forward.next t i)).l2) -
      ((g.forward.counts (g.forward.next t j)).h0-(g.forward.counts (g.forward.next t j)).l2) := by
  change _=((six eq D q u (t.extend i).r (t.extend i).h).h0 -
    (six eq D q u (t.extend i).r (t.extend i).h).l2) -
    ((six eq D q u (t.extend j).r (t.extend j).h).h0 -
    (six eq D q u (t.extend j).r (t.extend j).h).l2)
  simp only [drift,excess,Stem.start,six,(t.more i lt).1,(t.more i lt).2,
    (t.more j lt).1,(t.more j lt).2,child_zero]

theorem Layout.exclude {m l : ℤ} (pd : 0<m) (pl : 0<l)
    (res : (3*m+4*l)%4=2) (par : g.width%2=1)
    (cnt : six eq D q u v 0=⟨m+l,m,m,l,l,l⟩) : False := by
  have sp := g.split3
  have sq := g.splitQ
  let st : Stem q b v := Stem.start (by omega)
  have lv : u<a := by omega
  obtain ⟨r,_,row,_⟩ := g.row_seed cnt
  refine from_residues (Y:=Stem 3 a u) g.sp g.primes g.odd g.forward st m l g.width r pd pl
    res par row ?_ ?_
  · change g.listed (b-(v+1))=labels _
    rw [show b-(v+1)=d by omega,g.pooling]
    funext i k
    rw [pool,sum_eq_single 0]
    · rw [g.old,g.list_seed pd pl cnt]
    · exact fun z _ nz => g.no_near pd pl res cnt z nz i k
    simp
  intro t pos ev od i j
  change 0 < b-t.r at pos
  have gt := Nat.sub_pos_iff_lt.mp pos
  refine ⟨g.backward t i j gt ⟨ev,od⟩,Stem.start lv,?_,?_,g.turn_mass t i j gt lv⟩
  · obtain ⟨x,hx,arm⟩ := g.arm
    exact ⟨x,hx,(g.cross x hx).resolve_right arm,arm⟩
  change gapAt B q (a-(u+1)) d 0 g.second=3*g.width
  rw [show a-(u+1)=c by omega,g.start_gap pd pl res cnt]

end OrderFour.Ternary
