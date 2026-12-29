import OrderFour.FilterBinary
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

/-- Geometry of one odd line, before choosing any permutation. -/
structure Line (F : ZMod N → ZMod N → ℂ) (α : ZMod N → Atoms.Stream p)
    (D R T : Finset (ZMod N)) (j : Fin a) where
  parts : Fin p → Finset (ZMod N)
  deeper : Fin p → Finset (ZMod N)
  x0 : Word p
  y0 : Word p
  inD : ∀ i, deeper i ⊆ D
  rank : ∀ i, RankOne F R (parts i)
  width : ∀ i, (parts i).card ∣ T.card
  next : ∀ i, p * (deeper i ∩ R).card = R.card
  occ : ∀ i, (deeper i ∩ R).Nonempty
  row : ∀ i, ∀ x ∈ deeper i ∩ R, prefixOf (α x) j.rev.val=x0 ∧ α x j.rev.val=i
  col : ∀ y ∈ T, prefixOf (α y) j.val=y0
  which : ∀ i y, y ∈ parts i ↔ y ∈ T ∧ α y j.val=i

variable {j : Fin a} (line : Line F α D R T j)

def batch {ι : Type} [Fintype ι] (p : ι → Box N a b) :=
  (univ : Finset ι).val.map p

def Line.input (H : ZMod N → ZMod N → Finset (Fin a))
    (G : ZMod N → ZMod N → Finset (Fin b)) (u v : ℕ) :=
  batch fun i => box D R (line.parts i) H G u v

def Line.output (H : ZMod N → ZMod N → Finset (Fin a))
    (G : ZMod N → ZMod N → Finset (Fin b)) (u v : ℕ) :=
  batch fun i => box (line.deeper i) (line.deeper i ∩ R) T
    (fun x y => insert j (H x y)) G (u+1) v

omit [NeZero N] in
theorem Line.cover (y) (hy : y ∈ T) : ∃ i, y ∈ line.parts i :=
  ⟨_,(line.which _ _).mpr ⟨hy,rfl⟩⟩

omit [NeZero N] in
theorem Line.tracked (fresh : ∀ x ∈ R, ∀ y ∈ T, j ∉ H x y)
    (old : ∀ i, Track F D R (line.parts i) α β H G u v) (i : Fin p) :
    Track F (line.deeper i) (line.deeper i ∩ R) T α β
      (fun x y => insert j (H x y)) G (u+1) v := by
  refine Track.line line.parts old line.width line.cover j fresh ?_ (line.inD i)
  intro m n ne y hy z hz
  obtain ⟨sy,vy⟩ := (line.which m y).mp hy
  obtain ⟨sz,vz⟩ := (line.which n z).mp hz
  exact ⟨(line.col _ sy).trans (line.col _ sz).symm,by rw [vy,vz];exact ne⟩

theorem Line.match (old : ∀ i, Track F D R (line.parts i) α β H G u v)
    (fp : Frozen α R T H) (fq : Frozen β R T G)
    (τ : Perms p) (σ : Perms q) (i : Fin p) :
    ((box (line.deeper i) (line.deeper i ∩ R) T
      (fun x y => insert j (H x y)) G (u+1) v).filter α β τ σ).live =
      ((box D R (line.parts (τ line.x0 line.y0 i)) H G u v).filter α β τ σ).live := by
  obtain ⟨x,hx⟩ := line.occ i
  let k := τ line.x0 line.y0 i
  have xr := (mem_inter.mp hx).2
  ext y
  rw [Box.mem,Box.mem]
  dsimp only [box,Box.pass]
  constructor
  · rintro ⟨yt,test⟩
    have hit := (test x hx).1 j (mem_insert_self _ _)
    obtain ⟨px,dx⟩ := line.row i x hx
    rw [px,dx,line.col _ yt] at hit
    have yi := (line.which k y).mpr ⟨yt,hit.symm⟩
    refine ⟨yi,fun z hz => ?_⟩
    have past : lineTest α τ x y (H x y) :=
      fun m hm => (test x hx).1 _ (mem_insert_of_mem hm)
    have labels := (old k).same _ xr _ hz _ yi
    exact ⟨fp.move xr hz yt labels.1 past,fq.move xr hz yt labels.2 (test x hx).2⟩
  · rintro ⟨yi,pass⟩
    obtain ⟨yt,yi⟩ := (line.which _ y).mp yi
    refine ⟨yt,fun z hz => ⟨?_,(pass z (mem_inter.mp hz).2).2⟩⟩
    intro m hm
    rcases mem_insert.mp hm with rfl|h
    · obtain ⟨px,dx⟩ := line.row i z hz
      rw [px,dx,line.col _ yt,yi]
    · exact (pass _ (mem_inter.mp hz).2).1 _ h

theorem Line.run (old : ∀ i, Track F D R (line.parts i) α β H G u v)
    (fp : Frozen α R T H) (fq : Frozen β R T G)
    (τ : Perms p) (σ : Perms q) (A B : Finset (ZMod N)) :
    Run A B F ((line.input H G u v).map (Box.filter α β τ σ))
      ((line.output H G u v).map (Box.filter α β τ σ)) := by
  let U := fun i => ((box D R (line.parts i) H G u v).filter α β τ σ).live
  let child := fun i => line.deeper i ∩ R
  let m := τ line.x0 line.y0
  have hh : (line.output H G u v).map (Box.filter α β τ σ) =
      packets (fun i => ⟨child i,U (m i),p*(p^u*q^v)⟩) := by
    rw [Line.output,batch,Multiset.map_map,packets]
    congr 1
    funext i
    have c := line.match old fp fq τ σ i
    change Packet.mk (line.deeper i ∩ R) _ (p^(u+1)*q^v) = _
    rw [pow_succ',mul_assoc]
    exact congrArg (fun t => Packet.mk (child i) t (p*(p^u*q^v))) c
  rw [hh,Line.input,batch,Multiset.map_map]
  exact Run.line (A:=A) (B:=B) (k:=p^u*q^v) m child line.parts U line.rank (fun i => inter_subset_right)
    (fun i => Box.sub _ _ _ _ (box D R (line.parts i) H G u v)) line.next

end OrderFour.History
