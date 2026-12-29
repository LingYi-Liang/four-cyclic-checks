import OrderFour.TwoContrasts
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}


variable (t : Interior M A B D e P Q f π ρ j k)






variable {t}

variable [Fintype ι] {u : Fin p} {s : Fin q} (c : Corners t i u s)


variable {l n : ι} (hp : 2<p) (hq : 2<q)


open Changes
variable (g : OppositeBlocks t i) (red : t.Reduced) (pr : Primes p q)

variable {g} (aux : Extra g s n x y)

structure CompatibleOutput (g : OppositeBlocks t i) (n : ι) (y : ZMod N)
    (u : Fin p) (T : Finset (ZMod N)) : Prop where
  member : Available M A B D e P Q (sameGroup t.dep j k D) T
  sat : Saturated A B (twisted (shearPhase e)) D T
  label : ∀ w ∈ T, (w.val:ZMod (index p q j k))=location t i u 0
  first : ∀ w ∈ T, contrast M e g.x g.z w=contrast M e g.x g.z (f i)
  second : ∀ w ∈ T, contrast M e g.x y w= -contrast M e g.x y (f n)
  start : u=0 → T ⊆ Q i

include aux red pr

theorem Extra.at_first (nz : g.H u 0≠0) : ∃ T, CompatibleOutput g n y u T := by
  obtain ⟨m,gm,lab,pm⟩ := g.at_label red nz
  obtain ⟨g'⟩ := g.shift gm lab pm
  obtain ⟨_,⟨o,go,po,qo⟩,r,b,gate,m1,m2⟩ := g'.partner red pr
  have dx := g.data.group.2.2 g.data.hx
  have dy := aux.used.2.2 aux.hy
  have mx : g.x ∈ P m := by rw [pm];exact g.data.hx
  have ex : r g.x=false := (mem_filter.mp (show g.x ∈ half D r false by rw [m1];exact mx)).2
  have eq : r g.x≠r y := by
    rw [ex]
    intro e
    have hit : y ∈ half D r false := mem_filter.mpr ⟨dy,e.symm⟩
    rw [m1,pm] at hit
    exact aux.outside hit
  obtain ⟨h,hs⟩ := select_side t gate dx dy eq (-contrast M e g.x y (f n))
    (by have := pair_values g.x y (f n) M e;omega)
  have sub : half (Q m) b h ⊆ Q m := filter_subset _ _
  have avail : Available M A B D e P Q (sameGroup t.dep j k D) (half (Q m) b h) :=
    Or.inr ⟨m,o,gm,go,qo,r,b,gate,m1,m2.trans po.symm,h,rfl⟩
  refine ⟨_,avail,gate.cols h,fun _ hw => (t.address gm (sub hw)).trans lab,
    fun _ hw => g.on_sign red nz gm lab pm (sub hw),hs,?_⟩
  intro hu
  have key : t.key m=t.key i := by simpa [location,hu] using lab
  have same := t.separate red gm g.data.group key mx g.data.hx
  exact sub.trans (subset_of_eq (congrArg Q same))

theorem Extra.at_second (zero : g.H u 0=0) : ∃ T, CompatibleOutput g n y u T := by
  have c := g.off red zero aux.off
  obtain ⟨l,o,gl,go,el,eo,ql,r,b,gate,fst,snd⟩ := (c.exchange pr.odd (pr.odd.trans pr.lt) g).2.1
  obtain ⟨m,gm,lab,pm⟩ := aux.same_set red pr zero
  have dx := g.data.group.2.2 g.data.hx
  have dz := g.data.group.2.2 g.data.hz
  have mx : g.x ∈ P m := by rw [pm];exact aux.adj
  have mz := projected_binary g red _ zero gm lab mx
  have split : r g.x≠r g.z := by
    intro eq
    apply mz
    have x0 : g.x ∈ half D r (r g.x) := mem_filter.mpr ⟨dx,rfl⟩
    have z0 : g.z ∈ half D r (r g.x) := mem_filter.mpr ⟨dz,eq.symm⟩
    cases e0 : r g.x
    · rw [e0,fst] at x0 z0
      rw [← t.separate red gl gm (el.trans lab.symm) x0 mx]
      exact z0
    · rw [e0,snd] at x0 z0
      rw [← t.separate red go gm (eo.trans lab.symm) x0 mx]
      exact z0
  obtain ⟨b0,v⟩ := select_side t gate dx dz split _ (pair_values g.x g.z (f i) M e)
  have col := Interior.same_columns gl gm (g.none _ gl _ _ el) (g.none _ gm _ _ lab)
    (el.trans lab.symm)
  have available : Available M A B D e P Q (sameGroup t.dep j k D) (half (Q l) b b0) :=
    Or.inr ⟨l,o,gl,go,ql.symm,r,b,gate,fst,snd,b0,rfl⟩
  have sub : half (Q l) b b0 ⊆ Q m := (filter_subset _ _).trans (subset_of_eq col)
  exact ⟨_,available,gate.cols b0,fun _ hw => (t.address gm (sub hw)).trans lab,
    v,fun _ hw => aux.off_sign red zero gm lab pm (sub hw),
    fun h => (c.left h).elim⟩

theorem Extra.offer_all (w : Fin p) : ∃ T, CompatibleOutput g n y w T := by
  by_cases h : g.H w 0=0
  · exact aux.at_second red pr h
  · exact aux.at_first red pr h

end OrderFour.Advance
