import OrderFour.PaintTape
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
open Tiling Terminal
variable {p q a b : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Cyclic p q a b)} {S U V : Finset (Place (4*p^a*q^b))}
variable {π : Cyclic p q a b →+* ZMod (p^a)} {ρ : Cyclic p q a b →+* ZMod (q^b)}
variable (h : Primes p q)

variable {H : Marks (4*p^a*q^b) a} {G : Marks (4*p^a*q^b) b}
variable {L K : Log p q a b (p^a*q^b) A B e}

def readMarks {N n} (A B : Finset (ZMod N)) (H : Marks N n) :=
  fun x : ↥A => fun y : ↥B => H x.val y.val

omit [NeZero p] [NeZero q] in
theorem read_backward {n : ℕ} (H : Marks (4*p^a*q^b) n) :
    readMarks B A (backward H)=History.turn (readMarks A B H) := rfl

theorem at_end {N n} {A B : Finset (ZMod N)} {x y : ZMod N}
    (H : Marks N n) (hx : x ∈ A) (hy : y ∈ B) :
    before H n x y=extendMask (readMarks A B H) x y := by
  rw [before_full,extendMask,dif_pos hx,dif_pos hy];rfl

theorem batch_reindex {I J : Type} [Fintype I] [Fintype J] {N a b : ℕ}
    (f : I → Box N a b) (d : J ≃ I) : batch f=batch (fun j => f (d j)) := by
  have eq : (univ : Finset I)=univ.map d.toEmbedding := by
    ext i
    rw [mem_map]
    exact iff_of_true (mem_univ _) (by obtain ⟨j,rfl⟩ := d.surjective i;exact ⟨j,mem_univ _,rfl⟩)
  rw [batch,batch,eq,map_val,Multiset.map_map];rfl

def CompleteTape (h : Primes p q) (A B : Finset (Cyclic p q a b)) (e : Bool)
    (H : Marks (4*p^a*q^b) a) (G : Marks (4*p^a*q^b) b)
    (L : Log p q a b (p^a*q^b) A B e) :=
  Tape (p^a*q^b) A B e (firstAxis h) (secondAxis h) H G
    (origin p q a b A B) (mirror (origin p q a b B A)) L

theorem marked_process (sp : Spectral A B) (two : B.card%4=2) (e : Bool) :
    ∃ H G L, CompleteTape h A B e H G L := by
  have env := cyclic_setting h sp two
  have p0 := partition_process h sp two e
  unfold ProcessExists at p0
  exact p0.annotate env (env.start e)

variable {h} (env : Setting p q a b (p^a*q^b) A B) (path : CompleteTape h A B e H G L)

include env path

theorem CompleteTape.mirror :
    CompleteTape h B A e (backward H) (backward G) (L.reverse.map (Visit.turn env)) := by
  unfold CompleteTape at path ⊢
  have m := path.turn env (env.start e)
  rw [mirror_twice] at m
  exact m

theorem CompleteTape.reached : Reached h e (readMarks A B H) (readMarks A B G) := by
  let m := Fintype.card ↥A
  let d : Fin m ≃ ↥A := (Fintype.equivFin ↥A).symm
  let last (i : ↥A) := (beginAt p q a b B A i).turn
  let t (i : Fin m) := last (d i)
  refine ⟨m,fun i => (t i).row.parent,fun i => (t i).row.pts,fun i => (t i).col.pts,
    fun _ => before H a,fun _ => before G b,
    fun _ => B.card.factorization p,fun _ => B.card.factorization q,?_,?_,?_,?_,?_⟩
  · constructor
    · exact fun i => single_row (d i).property env.sp.symm.1
    intro x hx y hy
    obtain ⟨k,hk⟩ := d.surjective ⟨x,hx⟩
    refine ⟨k,⟨show x ∈ {(d k).val} by rw [hk];simp,hy⟩,?_⟩
    intro j h
    exact d.injective (Subtype.ext ((mem_singleton.mp h.1).symm.trans
      (congrArg Subtype.val hk).symm))
  · exact fun i => singleton_subset_iff.mpr (around_self _ _ _ _ (d i).property)
  · intro i x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    simp [Same]
  · intro i x hx y hy
    have mem : x ∈ A := (mem_singleton.mp hx).symm ▸ (d i).property
    exact ⟨at_end H mem hy,at_end G mem hy⟩
  unfold CompleteTape at path
  have prog := path.arrival env
  have inj : Function.Injective last :=
    fun _ _ e => begin_inj p q a b B A (congrArg Place.turn e)
  unfold OrderFour.Process.mirror origin at prog
  rw [family_exchange] at prog
  change Program _ _ _ _ _ _ _ (paint p q H G (family last)) at prog
  rw [paint_family inj,batch_reindex _ d] at prog
  exact prog

end OrderFour.Process
