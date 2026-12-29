import OrderFour.Cut
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Tiling.Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

open Histories Atoms Tiling
variable {D W : Finset (Cyclic p q a b)}
variable {c t : Cyclic p q a b → Bool}
variable {H H' : Cyclic p q a b → Cyclic p q a b → Finset (Fin a)}
variable {G G' : Cyclic p q a b → Cyclic p q a b → Finset (Fin b)}
variable {τ : Perms p} {σ : Perms q}

variable (d : Cut h e l r)
variable {x z : ↥A} {y w : ↥B}

omit [NeZero p] [NeZero q] in
theorem third {X : Type*} {U : Finset X} {i j k : X}
    (two : U.card=2) (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U)
    (ij : i≠j) (ik : i≠k) : j=k := by
  obtain ⟨x,y,_,e⟩ := card_eq_two.mp two
  simp only [e,mem_insert,mem_singleton] at hi hj hk
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    rcases hk with rfl|rfl <;> first | rfl | contradiction

theorem Cut.row_pass (sp : Spectral A B) (two : B.card%4=2)
    (hx : x.val ∈ d.rows) (hy : y.val ∈ d.cols)
    (ok : y.val ∈ Live h A B l r τ σ x.val) (i : Bool) :
    ∃ z : ↥A, z.val ∈ half d.rows d.rg i ∧ y.val ∈ Live h A B l r τ σ z.val := by
  obtain ⟨z,⟨hz,lt⟩,_⟩ := d.post sp two τ σ i
  have zr := (mem_filter.mp hz).1
  let v : ↥A := ⟨z,(d.gate.cols false).rows zr⟩
  have prior := ((d.product sp two hx hy).mp ok).1
  exact ⟨v,hz,(d.test (x:=v) zr hy).mpr ⟨prior _ zr,lt _ hy⟩⟩

theorem Cut.col_pass (sp : Spectral A B) (two : B.card%4=2)
    (hx : x.val ∈ d.rows) (hy : y.val ∈ d.cols)
    (ok : y.val ∈ Live h A B l r τ σ x.val) (i : Bool) :
    ∃ w : ↥B, w.val ∈ half d.cols d.cg i ∧ w.val ∈ Live h A B l r τ σ x.val := by
  obtain ⟨w,⟨hw,lt⟩,_⟩ := d.pre sp two τ σ i
  have wc := (mem_filter.mp hw).1
  let v : ↥B := ⟨w,(d.gate.rows false).cols wc⟩
  have later := ((d.product sp two hx hy).mp ok).2
  exact ⟨v,hw,(d.test (y:=v) hx wc).mpr ⟨lt _ hx,later _ wc⟩⟩

theorem Cut.rows_together (g : Sweep h e u v l r) (sp : Spectral A B) (two : B.card%4=2)
    (hx : x.val ∈ d.rows) (hy : y.val ∈ d.cols) (ne : x ≠ z)
    (ok : y.val ∈ Live h A B l r τ σ x.val) (ok' : y.val ∈ Live h A B l r τ σ z.val) :
    z.val ∈ d.rows ∧ d.rg x.val ≠ d.rg z.val := by
  obtain ⟨m,hm,mt⟩ := d.row_pass sp two hx hy ok (!(d.rg x.val))
  obtain ⟨mem,opp⟩ := mem_filter.mp hm
  have un : d.rg x.val ≠ d.rg m.val := by rw [opp];simp
  have same := third ((g.blocks sp two τ σ).column y.property)
    (mem_filter.mpr ⟨x.property,ok⟩) (mem_filter.mpr ⟨z.property,ok'⟩)
    (mem_filter.mpr ⟨m.property,mt⟩) (fun s => ne (Subtype.ext s))
    (fun s => un (congrArg d.rg s))
  rw [same]
  exact ⟨mem,un⟩

theorem Cut.cols_together (g : Sweep h e u v l r) (sp : Spectral A B) (two : B.card%4=2)
    (hx : x.val ∈ d.rows) (hy : y.val ∈ d.cols) {w : Cyclic p q a b} (ne : y.val ≠ w)
    (ok : y.val ∈ Live h A B l r τ σ x.val) (ok' : w ∈ Live h A B l r τ σ x.val) :
    w ∈ d.cols ∧ d.cg y.val ≠ d.cg w := by
  obtain ⟨m,hm,mt⟩ := d.col_pass sp two hx hy ok (!(d.cg y.val))
  obtain ⟨mem,opp⟩ := mem_filter.mp hm
  have un : d.cg y.val ≠ d.cg m.val := by rw [opp];simp
  have same := third ((g.blocks sp two τ σ).row x.property) ok ok' mt ne
    (fun s => un (congrArg d.cg s))
  rw [same]
  exact ⟨mem,un⟩

end OrderFour.History
