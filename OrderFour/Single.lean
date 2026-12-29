import OrderFour.Permutations


set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {A B : Finset (Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

/-- One sign at a time. The terminal support is computed from that
sign's own selected positions. No comparison with the other sign
and no half cardinalities are assumed. -/
structure Single (h : Primes p q) (e : Bool) (u v : ℕ) (A B : Finset (Cyclic p q a b))
    (f : ↥A → ↥B → Bool) (l : ↥A → ↥B → Finset (Fin a)) (r : ↥A → ↥B → Finset (Fin b)) where
  nl : ↥A → ↥B → ℕ
  nr : ↥A → ↥B → ℕ
  group : ↥A → ↥B → Bool
  lc : ∀ x y, (l x y).card=u
  rc : ∀ x y, (r x y).card=v
  route : ∀ i j, let c := PlanL h A (fun x => l x j)
                 let d := PlanR h A (fun x => r x j)
                 Walk c d (trace c i (nl i j)) (trace d i (nr i j))
  first : ∀ i j z, let c := PlanL h A (fun x => l x j)
                   let d := PlanR h A (fun x => r x j)
                   z ∈ current c d (trace c i (nl i j)) (trace d i (nr i j)) →
                    nl z j=nl i j ∧ nr z j=nr i j ∧ f z j=f i j
  low : ∀ i j, f i j=false → group i j=bit i.val
  run : ∀ t s, ∃ k, A.card=2*k ∧
    Run A B (twisted (shearPhase e)) (Filtering.start A B) (finish A (Live h A B l r t s) k)
  both : ∀ t s, ∀ i z : ↥A, ∀ j : ↥B, i ≠ z →
    j.val ∈ Live h A B l r t s i.val → j.val ∈ Live h A B l r t s z.val →
    group i j ≠ group z j ∧
    (f i j=true → ∀ w ∈ Live h A B l r t s i.val, j.val ≠ w → lowBit j.val ≠ lowBit w)

variable {e : Bool} (c : Single h e u v A B f l r)
include c

theorem Single.two (sp : Spectral A B) (j : ↥B) (t : Perms p) (s : Perms q) :
    ∃ i z : ↥A, i ≠ z ∧ j.val ∈ Live h A B l r t s i.val ∧ j.val ∈ Live h A B l r t s z.val := by
  obtain ⟨k,n,run⟩ := c.run t s
  have pk : 0<k := by have := card_pos.mpr sp.1;omega
  have data := run.sparse (Rect.Pairing.signed sp (Nat.mul_assoc 4 _ _) e) pk n (Live.sub h t s)
  obtain ⟨x,y,d,e'⟩ := card_eq_two.mp (data.column j.property)
  have i : x ∈ fibre A (Live h A B l r t s) j.val := by rw [e'];simp
  have z : y ∈ fibre A (Live h A B l r t s) j.val := by rw [e'];simp
  obtain ⟨x1,x2⟩ := mem_filter.mp i
  obtain ⟨z1,z2⟩ := mem_filter.mp z
  exact ⟨⟨x,x1⟩,⟨y,z1⟩,fun t => d (congrArg Subtype.val t),x2,z2⟩

theorem Single.half (sp : Spectral A B) (j : ↥B) (k : Bool) :
    Exact (PlanL h A (fun x => l x j)) (PlanR h A (fun x => r x j))
      (side univ (fun x => c.group x j) k) 0 0 := by
  intro a b
  let t := forColumn (lettersP h j.val) a
  let s := forColumn (lettersQ h j.val) b
  have test := fun i : ↥A => Live.pass (l:=l) (r:=r) h a b j i
  obtain ⟨x,z,d,hx,hz⟩ := c.two sp j t s
  have opp := (c.both t s x z j d hx hz).1
  obtain ⟨i,hi,g⟩ : ∃ i : ↥A, j.val ∈ Live h A B l r t s i.val ∧ c.group i j=k := by
    by_cases u : c.group x j=k
    · exact ⟨x,hx,u⟩
    have aux : ∀ a b k : Bool, a ≠ b → a ≠ k → b=k := by decide
    exact ⟨z,hz,aux _ _ _ opp u⟩
  refine ⟨i,⟨mem_filter.mpr ⟨mem_univ _,g⟩,(test i).mp hi⟩,?_⟩
  intro y hy
  by_contra ne
  exact (c.both t s y i j ne ((test y).mpr hy.2) hi).1
    ((mem_filter.mp hy.1).2.trans g.symm)

def Single.initial (sp : Spectral A B) (j : ↥B) :
    Initial (PlanL h A (fun x => l x j)) (PlanR h A (fun x => r x j))
      u v (fun x => f x j) (fun x => c.group x j) where
  nl := fun x => c.nl x j
  nr := fun x => c.nr x j
  path := fun i => c.route i j
  mono := fun x z hz => (c.first x j z hz).2.2
  valid := by
    intro k
    have exact1 := c.half sp j k
    have lc (i : ↥A) : ((PlanL h A (fun x => l x j)).tail 0 i).card = u :=
      (finite_count _ _ i).trans (c.lc _ _)
    have rc (i : ↥A) : ((PlanR h A (fun x => r x j)).tail 0 i).card = v :=
      (finite_count _ _ i).trans (c.rc _ _)
    refine ⟨fun x _ => lc x,fun x _ => rc x,exact1.size (fun x _ => lc x) (fun x _ => rc x),
      fun x hx z hz ne => separate_of_targets ?_ hx hz ne⟩
    intro t s x hx z hz px qx pz qz
    exact (exact1 t s).unique ⟨hx,px,qx⟩ ⟨hz,pz,qz⟩

theorem Single.on_low {l' : ↥A → ↥B → Finset (Fin a)} {r' : ↥A → ↥B → Finset (Fin b)}
    (sp : Spectral A B) (c' : Single h (!e) u v A B f l' r')
    (x : ↥A) (j : ↥B) (lo : f x j=false) : l x j=l' x j ∧ r x j=r' x j := by
  obtain ⟨hp,hq,_,_⟩ := Primes_bounds h
  exact same_on_low hp hq h.pq (c.initial sp j) (c'.initial sp j)
    (fun i low => (c.low i j low).trans (c'.low i j low).symm) x lo

end OrderFour.Selections
