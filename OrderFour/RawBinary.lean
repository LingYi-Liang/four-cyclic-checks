import OrderFour.TransportPath
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections
variable {N M : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
variable {r t : ZMod N → Bool} {J : ZMod N → ZMod N → Prop}

variable {p q a b u v : ℕ}
variable {α : ZMod N → Atoms.Stream p} {β : ZMod N → Atoms.Stream q}
variable {L L' : ZMod N → Finset (Fin a)} {S S' : ZMod N → Finset (Fin b)}

variable {H H' : ZMod N → ZMod N → Finset (Fin a)}
variable {G G' : ZMod N → ZMod N → Finset (Fin b)}

open Filtering Histories Atoms
open scoped Classical
variable {τ : Perms p} {σ : Perms q}

theorem Preserves.split (gate : Switch M A B e D W r t)
    (sp : Spectral A B) (eq : N=4*M) (two : B.card%4=2)
    (fp : Frozen α D W H) (fq : Frozen β D W G) (u v : ℕ) :
    Preserves A B (twisted (shearPhase e)) α β
      (onCols D W t H G u v) (onRows D W r H G u v) := by
  intro prev
  have g := Tracked.two.mp prev
  have old : ∀ j, Track (twisted (shearPhase e)) D D (half W t j) α β H G u v := by
    intro j
    cases j
    · exact g.1
    · exact g.2
  have same : Common D W H G := fun x hx z hz y hy =>
    (old (t y)).same x hx z hz y (mem_filter.mpr ⟨hy,rfl⟩)
  have out (i) := Track.split gate sp eq two i old
  exact ⟨Tracked.two.mpr ⟨out false,out true⟩,
    fun τ σ => (binary_run gate fp fq same τ σ u v).1⟩

theorem Preserves.restore [NeZero p] [NeZero q] (h : Primes p q)
    (gate : Switch M A B e D W r t)
    (sp : Spectral A B) (eq : N=4*M) (width : W.card=2*p^u*q^v)
    (fp : Frozen α D W H) (fq : Frozen β D W G) :
    Preserves A B (twisted (shearPhase e)) α β
      (onRows D W r H G u v) (onCols D W t H G u v) := by
  intro prev
  have g := Tracked.two.mp prev
  have old : ∀ i, Track (twisted (shearPhase e)) D (half D r i) W α β H G u v := by
    intro i
    cases i
    · exact g.1
    · exact g.2
  have same : Common D W H G := fun _ hx _ hz _ hy =>
    Track.before_restore h gate sp eq width old hx hz hy
  have out (j) := Track.restore h gate sp eq width old j
  exact ⟨Tracked.two.mpr ⟨out false,out true⟩,
    fun τ σ => (binary_run gate fp fq same τ σ u v).2⟩

omit [NeZero N] in
theorem transport_clash {x z : ZMod N} (ex : L x = L' x) (ez : L z = L' z)
    (h : (Selections.finite α L).clash 0 x z) :
    (Selections.finite α L').clash 0 x z := by
  simpa only [Plan.clash,Plan.tail,Selections.finite,ex,ez] using h

/-- Changes to the record outside the rectangle have no effect. -/
theorem Preserves.relabel (agree : ∀ x ∈ R, ∀ y ∈ T, H x y=H' x y ∧ G x y=G' x y)
    (D : Finset (ZMod N)) (u v : ℕ) :
    Preserves A B F α β {box D R T H G u v} {box D R T H' G' u v} := by
  intro prev
  have old : Track F D R T α β H G u v := prev _ (Multiset.mem_singleton_self _)
  constructor
  · intro z hz
    rw [Multiset.mem_singleton.mp hz]
    change Track F D R T α β H' G' u v
    constructor
    · intro x hx
      have h := old.each x hx
      refine ⟨fun y hy => by rw [← (agree x hx y hy).1];exact h.boundL _ hy,
        fun y hy => by rw [← (agree x hx y hy).2];exact h.boundR _ hy,?_⟩
      intro y hy w hw ne bad
      exact h.sep _ hy _ hw ne fun d => bad (d.imp
        (transport_clash (agree _ hx _ hy).1 (agree _ hx _ hw).1)
        (transport_clash (agree _ hx _ hy).2 (agree _ hx _ hw).2))
    · intro x hx z hz y hy
      obtain ⟨a,b⟩ := old.same _ hx _ hz _ hy
      exact ⟨(agree _ hx _ hy).1.symm.trans (a.trans (agree _ hz _ hy).1),
        (agree _ hx _ hy).2.symm.trans (b.trans (agree _ hz _ hy).2)⟩
  · intro τ σ
    have eq : (box D R T H G u v).filter α β τ σ =
        (box D R T H' G' u v).filter α β τ σ := by
      have e : ((box D R T H G u v).filter α β τ σ).live =
          ((box D R T H' G' u v).filter α β τ σ).live := by
        ext y
        rw [Box.mem,Box.mem]
        dsimp only [box,Box.pass]
        refine and_congr_right fun hy => forall_congr' fun x => forall_congr' fun hx => ?_
        rw [(agree x hx y hy).1,(agree x hx y hy).2]
      exact congrArg (fun W => Packet.mk R W (p^u*q^v)) e
    rw [Multiset.map_singleton,Multiset.map_singleton,eq]
    exact .unchanged _

end OrderFour.History
