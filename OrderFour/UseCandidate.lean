import OrderFour.BoundaryStage
import OrderFour.Frontier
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
variable (l : Least M A B e π ρ S)

variable {rep : ↥S → ZMod N}
variable (t : Interior M A B D e (rowsOf S) (colsOf S) rep π ρ j k)

include env l t

theorem Least.same_rows (m : ↥S) (pos : Level j.rev.val k.rev.val m)
    (sub : rowsOf S m ⊆ D)
    (dep : t.dep=l.stage.depths) (n : ↥S) (same : rowsOf S n=rowsOf S m) :
    Level j.rev.val k.rev.val n := by
  obtain ⟨left,right⟩ := l.dynamic env pos
  obtain ⟨x,hx,z,hz,d⟩ := left j.rev.isLt
  obtain ⟨y,hy,w,hw,e⟩ := right k.rev.isLt
  obtain ⟨a,ha,b,hb,h1,h2⟩ := cross_pair (fun x => digitsOf π x j.rev.val)
    (fun x => digitsOf ρ x k.rev.val) x z y w hx hz hy hw d e
  have g := t.rel (i:=n) (sub ha) h1 h2 (by rw [same];exact ha) (by rw [same];exact hb)
  rw [dep] at g
  exact ⟨g.1,g.2.1⟩

theorem Least.no_candidate (dep : t.dep=l.stage.depths) (h : Candidate t) : False := by
  have pos (m : ↥S) (g : sameGroup t.dep j k D m) : Level j.rev.val k.rev.val m := by
    rw [dep] at g
    exact ⟨g.1,g.2.1⟩
  have parent : Root p q j.rev.val k.rev.val A D := ⟨t.sub,t.whole⟩
  rcases h with ⟨i,n,_,gi,gn,pi,pn,_,_,gate,left,right⟩|⟨m,gm,rest⟩
  · exact l.forbid_gate env parent j.rev.isLt.le k.rev.isLt.le
      (pos _ gi) (pos _ gn) pi pn gate left right
  have lev := pos m gm
  obtain ⟨px,qx⟩ := l.dynamic env lev
  have same := l.same_rows env t m lev gm.2.2 dep
  have avail := fun T => l.ready (T:=T) env pos parent j.rev.isLt.le k.rev.isLt.le
    (px.mono gm.2.2) (qx.mono gm.2.2)
  rcases rest with (move|⟨_,pr⟩)|⟨T,⟨band⟩,_,all⟩
  · rcases move with ⟨i,fixed⟩|⟨i,fixed⟩|⟨r,band,τ,_,_,keys⟩|⟨r,band,τ,_,_,keys⟩
    · exact px.not_fixed j.rev.isLt fixed
    · exact qx.not_fixed k.rev.isLt fixed
    · apply l.toLowest.refuse env parent k.rev.isLt.le qx band
      intro i
      obtain ⟨u,rfl⟩ := τ.surjective i
      rw [← (keys u).2,← (keys u).1]
      exact (same _ (keys u).1).listed
    apply l.toLowest.swap.refuse env.swap parent.exchange j.rev.isLt.le px band
    intro i
    obtain ⟨u,rfl⟩ := τ.surjective i
    rw [← (keys u).2,← (keys u).1]
    exact (same _ (keys u).1).exchanged
  · rcases pr with ⟨T,⟨band⟩,_,all⟩|⟨T,⟨band⟩,_,all⟩
    · exact l.toLowest.no_prepared env parent k.rev.isLt.le (qx.mono gm.2.2) band
        (fun i => avail _ (all i))
    exact l.toLowest.swap.no_prepared env.swap parent.exchange j.rev.isLt.le (px.mono gm.2.2)
      band (fun i => (avail _ (all i)).swapped)
  exact l.toLowest.no_prepared env parent k.rev.isLt.le (qx.mono gm.2.2) band
    (fun i => avail _ (all i))

end OrderFour.Process
