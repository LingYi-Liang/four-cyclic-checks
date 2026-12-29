import OrderFour.Single


set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {A B : Finset (Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

/-- Compare two independent sign decompositions on a common type
mask. Neither their odd masks nor their intermediate partitions
are assumed to agree. -/
structure Oriented (h : Primes p q) (e : Bool) (u v : ℕ) (A B : Finset (Cyclic p q a b))
    (f : ↥A → ↥B → Bool) where
  l : ↥A → ↥B → Finset (Fin a)
  r : ↥A → ↥B → Finset (Fin b)
  rows : Single h e u v A B f l r
  cols : Single h e u v B A (fun y x => !(f x y))
    (fun y x => OrderFour.Pure.flip (l x y)) (fun y x => OrderFour.Pure.flip (r x y))

theorem Oriented.same (sp : Spectral A B)
    (c : Oriented h false u v A B f) (d : Oriented h true u v A B f) :
    c.l=d.l ∧ c.r=d.r := by
  have each (x : ↥A) (y : ↥B) : c.l x y=d.l x y ∧ c.r x y=d.r x y := by
    cases e : f x y
    · exact c.rows.on_low sp d.rows x y e
    · obtain ⟨l,r⟩ := c.cols.on_low sp.symm d.cols y x (by simp [e])
      have hl := congrArg OrderFour.Pure.flip l
      have hr := congrArg OrderFour.Pure.flip r
      simpa only [OrderFour.Pure.flip_flip] using And.intro hl hr
  exact ⟨funext fun x => funext fun y => (each x y).1,
    funext fun x => funext fun y => (each x y).2⟩

def Single.join (sp : Spectral A B) (c : Single h false u v A B f l r)
    (d : Single h true u v A B f l r) : Sheet h u v A B f l r where
  nl := c.nl
  nr := c.nr
  cl := c.lc
  cr := c.rc
  route := c.route
  first := c.first
  test := by
    intro j
    constructor
    intro pT qT
    let s := forColumn (lettersP h j.val) pT
    let t := forColumn (lettersQ h j.val) qT
    obtain ⟨m,eq,run⟩ := c.run s t
    obtain ⟨n,eq',run'⟩ := d.run s t
    have same : n=m := by omega
    subst n
    refine ⟨m,Live h A B l r s t,eq,Live.sub _ _ _,?_,fun x => Live.pass h pT qT j x,?_⟩
    · intro e
      cases e
      · exact run
      · exact run'
    · intro x z ne hx hz
      obtain ⟨sep,hi⟩ := c.both s t x z j ne hx hz
      have test := c.initial sp j
      have px := (Live.pass (l:=l) (r:=r) h pT qT j x).mp hx
      have pz := (Live.pass (l:=l) (r:=r) h pT qT j z).mp hz
      have equal := meet_signs (Primes_bounds h).1 (Primes_bounds h).2.1 h.pq
        test test rfl rfl px.1 px.2 pz.1 pz.2
      refine ⟨fun lo => ?_,hi⟩
      have lowz : f z j = false := equal.symm.trans lo
      rw [c.low x j lo,c.low z j lowz] at sep
      exact fun e => sep (by unfold bit;rw [e])

def Oriented.makeSheets (sp : Spectral A B)
    (c : Oriented h false u v A B f) (d : Oriented h true u v A B f) :
    Sheet h u v A B f c.l c.r ×
    Sheet h u v B A (fun y x => !(f x y))
      (fun y x => OrderFour.Pure.flip (c.l x y)) (fun y x => OrderFour.Pure.flip (c.r x y)) := by
  obtain ⟨le,re⟩ := c.same sp d
  have rows := d.rows
  have cols := d.cols
  rw [← le,← re] at rows cols
  exact ⟨c.rows.join sp rows,c.cols.join sp.symm cols⟩

end OrderFour.Selections
